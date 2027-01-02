import RegScript.Nano.Symbolic.ActiveSha

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage Extensions

variable {env : BVExpr.Assignment} {ctx : VM.Context}

private def frameParts (parts : List Value) : List Value :=
  parts.map fun v => (ReleaseWords.word v.length).map literal ++ v

private theorem frameParts_eq (parts : List Value) :
    (frameParts parts).map (readValue env) = StreamingSha.frameParts (parts.map (readValue env)) := by
  simp [frameParts, StreamingSha.frameParts, List.map_map, Function.comp_def, readValue, byte, literal]

private def readParts (os : List Nat) (count : Nat) (framed : Bool)
    (k : List Value → Handler) : Handler :=
  segmentList os count fun parts =>
    ensure (parts.all fun v => v.length ≤ 520) <|
      k (if framed then frameParts parts else parts)

private theorem readParts_eq (os : List Nat) (count : Nat) (framed : Bool)
    {k : List Value → Handler} {g : List Bytes → ReleaseMachine.Op Unit}
    (step : ∀ vs, Correct env ctx (k vs) (g (vs.map (readValue env)))) :
    Correct env ctx (readParts os count framed k)
      (StreamingSha.readParts os.head? count framed >>= g) := by
  simp only [readParts, StreamingSha.readParts, bind_assoc, pure_bind]
  refine segmentList_eq os count fun parts => ?_
  have len (v : Value) : (readValue env v).length = v.length := List.length_map _
  simp only [List.all_map, Function.comp_def, len]
  refine ensure_eq _ fun _ => ?_
  split
  · rw [← frameParts_eq]
    exact step _
  · exact step _

private def singleCode (k : Bool → Handler) : Handler := fun args =>
  k (StreamingSha.single args) args

private theorem singleCode_eq {k : Bool → Handler} {g : Bool → ReleaseMachine.Op Unit}
    (step : ∀ b, Correct env ctx (k b) (g b)) :
    Correct env ctx (singleCode k) (StreamingSha.singleCode >>= g) :=
  fun args s t h => step (StreamingSha.single args) args s t h

def activeJoin (os : List Nat) (dst : Nat) : Handler :=
  singleCode fun direct =>
    if direct then
      nextByte fun _ => nextByte fun sel => selected os sel fun value => lastStep (write dst value)
    else
      nextByte fun field =>
        readParts os (field.toNat % 128) (decide (128 ≤ field.toNat)) fun parts =>
          let len := parts.flatten.length
          ensure (len ≤ 520) (charge (VM.units len) (lastStep (write dst parts.flatten)))

theorem activeJoin_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (activeJoin os dst) (StreamingSha.join dst os.head?) := by
  unfold activeJoin StreamingSha.join
  refine singleCode_eq fun direct => ?_
  split
  · exact nextByte_eq fun _ => nextByte_eq fun sel => selected_eq os sel (writeLast_eq dst)
  refine nextByte_eq fun field => readParts_eq os _ _ fun parts => ?_
  have flat : (parts.map (readValue env)).flatten = readValue env parts.flatten := by
    simp only [readValue, List.map_flatten]
    rfl
  rw [← List.length_flatten, flat]
  simp only [readValue, List.length_map]
  exact ensure_eq _ fun _ => charge_eq _ (writeLast_eq dst parts.flatten)

private def checkState (raw : Value) (k : Midstate.State → Handler) : Handler :=
  ensure (40 ≤ raw.length ∧ raw.length ≤ 103) <|
    let s := Midstate.unpack raw
    fun args st => .split (Midstate.valid s) (k s args st) .reject

private theorem checkState_eq (raw : Value)
    {k : Midstate.State → Handler} {g : StreamingSha.State → ReleaseMachine.Op Unit}
    (step : ∀ s, StreamingSha.valid (Midstate.view env s) →
      Correct env ctx (k s) (g (Midstate.view env s))) :
    Correct env ctx (checkState raw k) (liftM (StreamingSha.decode (readValue env raw)) >>= g) := by
  have len : (readValue env raw).length = raw.length := List.length_map _
  simp only [checkState, ensure, StreamingSha.decode, len, guard, ← Midstate.unpack_eq]
  split
  · rename_i shape
    have size : (Midstate.unpack raw).pending.length < 64 := by
      simp only [Midstate.unpack, List.length_drop]
      omega
    intro args s t h
    simp only [Paths.eval, Midstate.valid_eq env _ size, pure_bind]
    split
    · rename_i ok
      exact step _ ok args s t h
    · exact .none
  · intro args s t _
    exact .none

private def readState (os : List Nat) (sel : UInt8) (k : Midstate.State → Handler) : Handler :=
  if sel = 0x20 then k Midstate.initial else selected os sel fun raw => checkState raw k

private theorem readState_eq (os : List Nat) (sel : UInt8)
    {k : Midstate.State → Handler} {g : StreamingSha.State → ReleaseMachine.Op Unit}
    (step : ∀ s, StreamingSha.valid (Midstate.view env s) →
      Correct env ctx (k s) (g (Midstate.view env s))) :
    Correct env ctx (readState os sel k) (if sel = 0x20 then pure StreamingSha.initial >>= g
      else do
        let raw ← ReleaseMachine.source os.head? sel
        let s ← liftM (StreamingSha.decode raw)
        g s) := by
  unfold readState
  split
  · exact step _ (by rw [Midstate.initial_eq]; unfold StreamingSha.valid StreamingSha.initial; decide)
  · exact selected_eq os sel fun raw => checkState_eq raw step

private def streamResult (f : StreamingSha.Fields) (dst : Nat) (s : Midstate.State)
    (parts : List Value) : Handler :=
  let n := parts.flatten.length
  let work := StreamingSha.blocks f.mode (s.pending.length + n)
  let out := Midstate.result f.mode s parts
  let body := charge (VM.units parts.length + work) <| counted 1 work <| lastStep <| write dst <|
    match f.mode with
    | .update => out
    | .finalize => out.take f.width
  fun args st => .split (Midstate.fits s n) (body args st) .reject

private theorem streamResult_eq (f : StreamingSha.Fields) (dst : Nat) (s : Midstate.State)
    (ok : StreamingSha.valid (Midstate.view env s)) (parts : List Value) :
    Correct env ctx (streamResult f dst s parts) (do
      let st := Midstate.view env s
      let xs := parts.map (readValue env)
      let len := (xs.map List.length).sum
      guard (st.count + len < 2^61)
      let work := StreamingSha.blocks f.mode (st.pending.length + len)
      ReleaseMachine.debit (VM.units xs.length + work)
      ReleaseMachine.hashCount 1 work
      let out := StreamingSha.result f.mode st xs
      ReleaseMachine.write dst (match f.mode with
        | .update => out
        | .finalize => out.take f.width)) := by
  have flat : (parts.map (readValue env)).flatten.length = parts.flatten.length := by
    simp only [readValue, List.length_flatten, List.map_map, Function.comp_def, List.length_map]
  have len : (Midstate.view env s).pending.length = s.pending.length := List.length_map _
  simp only [streamResult, ← List.length_flatten, flat, List.length_map, len, guard]
  by_cases size : (Midstate.view env s).count + parts.flatten.length < 2^61
  · rw [if_pos size, pure_bind]
    have result := Midstate.result_eq env f.mode s parts ok size
    have pass := (Midstate.fits_eq env s parts.flatten.length).mpr size
    simp only [show ∀ (p : Paths State), (Paths.split (Midstate.fits s parts.flatten.length)
      p .reject).eval env = p.eval env from fun p => by simp only [Paths.eval, pass, ↓reduceIte],
      Correct]
    rw [← result]
    refine charge_eq _ (counted_eq 1 _ ?_)
    cases f.mode
    · exact writeLast_eq dst _
    · simp only [readValue, ← List.map_take]
      exact writeLast_eq dst _
  · rw [if_neg size]
    intro args st t _
    simp only [Paths.eval, Midstate.fits_eq, size, ↓reduceIte]
    exact .none

def activeStream (os : List Nat) (dst : Nat) : Handler := fun args =>
  decoded (StreamingSha.readFields args) (fun f =>
    span f.headerSize fun _ =>
    readState os f.state fun s =>
    readParts os f.count f.framed (streamResult f dst s)) args

private theorem header_eq {k : StreamingSha.Fields → Handler}
    {g : StreamingSha.Fields → ReleaseMachine.Op Unit}
    (step : ∀ f, Correct env ctx (k f) (g f)) :
    Correct env ctx (fun args => decoded (StreamingSha.readFields args) k args)
      (do let f ← liftM (StreamingSha.readFields (← get).code); g f) := by
  intro args s t h
  exact decoded_eq (StreamingSha.readFields args) step args s t h

theorem activeStream_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (activeStream os dst) (StreamingSha.stream dst os.head?) := by
  unfold activeStream StreamingSha.stream
  exact header_eq fun f => span_eq _ fun _ => readState_eq os f.state fun s ok =>
    readParts_eq os f.count f.framed (streamResult_eq f dst s ok)

end RegScript.NanoBase.Symbolic.Frame
