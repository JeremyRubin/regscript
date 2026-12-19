import RegScript.CSourceExecRepeatFrame

namespace RegScript.CSource.ExecRange
open Driver ReleaseExecHeader
open ReleaseControl (Effects Invoke Directory Bytes)
open RegScript.CSource.ExecRange.Repeat (Visit)

private theorem enterRepeat {p : Machine σ} (parent : At outer ords ifs pos lim p)
    (count : UInt8) (body rest tail : Bytes) (u : σ)
    (ifsOk : ifs ≤ 32) (loopsOk : ords.length < 4) (width : body.length < 256)
    (fits : pos+3+body.length ≤ lim) (narrow : lim < 2^32) :
    ∃ (i : Fin 36) (j : Fin 4) (c : Machine σ),
      i.val = p.depth.toNat ∧ j.val = p.loops.toNat ∧
      materialize p tail (.ordinary (.loop count body rest)) (.loop u) = some c ∧
      Visit p c i j (pos+3) body.length 0 (count.toNat+1) ∧
      c.pos.toNat = pos+3 ∧ c.payload = u := by
  have d := parent.depth
  have l := parent.repeatDepth
  have df : p.depth.toNat < 36 := by omega
  have lf : p.loops.toNat < 4 := by omega
  let i : Fin 36 := ⟨p.depth.toNat,df⟩
  let j : Fin 4 := ⟨p.loops.toNat,lf⟩
  have di : Step.wordIndex 36 p.depth = some i := by simp [i,Step.wordIndex,df]
  have li : Step.wordIndex 4 p.loops = some j := by simp [j,Step.wordIndex,lf]
  let f := Repeat.words p (pos+3) body.length (count.toNat+1)
  let pushed := ScanStack.push {p with payload := u} i f (pos+3).toUInt64 f.resume.toUInt64 true
  let c := {pushed with
    slots.ordinals := fun k => if k = j then some 0 else p.slots.ordinals k
    inLoop := true
    ordinal := 0}
  have widen : count.toUInt16+1 = (count.toNat+1).toUInt16 := UInt16.toNat_inj.mp (by simp [UInt16.toNat_add])
  have entry : materialize p tail (.ordinary (.loop count body rest)) (.loop u) = some c := by
    simp only [materialize, HeaderControl.loop_limit, guard, lf, if_true, pure, bind, Option.bind_some, ExecuteControl.enterRepeat,
      FrameRepeat.initial, di, li, parent.pc,
      UInt8.toNat_ofNat_of_lt' width, widen, c, pushed, f, Repeat.words]
  refine ⟨i,j,c,rfl,rfl,entry,⟨?_,?_,materialize_prefix _ _ _ _ entry,?_,?_,?_,rfl,rfl⟩,?_,rfl⟩
  · simp [c,pushed,ScanStack.push,UInt32.toNat_add,Nat.mod_eq_of_lt (show p.depth.toNat+1 < 2^32 by omega)]
  · simp [c,pushed,ScanStack.push,UInt32.toNat_add,Nat.mod_eq_of_lt (show p.loops.toNat+1 < 2^32 by omega)]
  · simp [c,pushed,ScanStack.push,f]
  · simp [c]
  · simp [c,pushed,ScanStack.push,f,Repeat.words,Nat.mod_eq_of_lt (show pos+3+body.length < 2^32 by omega)]
  · simp [c,pushed,ScanStack.push,Nat.mod_eq_of_lt (show pos+3 < 2^64 by omega)]

private theorem visits {σ : Type} (header : Step.Mode → Machine σ → Option (Status × Machine σ))
    (transition : Transition σ)
    {p : Machine σ} (concrete : ∀ s, p.depth.toNat < s.depth.toNat → transition s =
      Step.call ⟨false,false⟩ (Step.withSourceRepeat header) s)
    (parent : At outer ords ifs pos lim p)
    (i : Fin 36) (j : Fin 4) (fi : i.val = p.depth.toNat) (oj : j.val = p.loops.toNat)
    (start size : Nat) (width : size < 256) (fits : start+size ≤ lim) (narrow : lim < 2^32)
    (count : UInt8) (run : Nat → σ → Option σ)
    (child : ∀ ord c, ord ≤ count.toNat → At outer (ord::ords) ifs start (start+size) c →
      Result transition c (start+size) (run ord c.payload))
    (remaining ord : Nat) (total : ord+remaining = count.toNat) (c : Machine σ)
    (path : Runs transition p (some c)) (pc : c.pos.toNat = start)
    (v : Visit p c i j start size ord (remaining+1)) :
    Result transition p (start+size)
      ((List.range' ord (remaining+1)).foldlM (fun st o => run o st) c.payload) := by
  induction remaining generalizing ord c with
  | zero =>
    have spec := child ord c (by omega) (v.atBody parent pc oj (by have := count.toNat_lt; omega))
    cases act : run ord c.payload with
    | none =>
      rw [act] at spec
      simpa [List.range'_succ, act, Result] using path.append spec
    | some u =>
      rw [act] at spec
      obtain ⟨b,moved,endPC,saved,val⟩ := spec
      have frame := v.after saved fi oj
      have ended : b.pos = b.limit := UInt64.toNat_inj.mp (endPC.trans frame.limit.symm)
      obtain ⟨t,close,where_,kept,payload⟩ := Repeat.pop frame parent fi oj ended fits narrow header
      rw [←concrete b (by rw [frame.depth]; omega)] at close
      have all := path.append (moved.append (.more close (.done t)))
      simpa [List.range'_succ,act,Result] using
        (show ∃ t, Runs transition p (some t) ∧ t.pos.toNat = start+size ∧ Kept p t ∧ t.payload = u from
          ⟨t,all,where_,kept,payload.trans val⟩)
  | succ n ih =>
    have spec := child ord c (by omega) (v.atBody parent pc oj (by have := count.toNat_lt; omega))
    rw [List.range'_succ,List.foldlM_cons]
    cases act : run ord c.payload with
    | none =>
      rw [act] at spec
      exact path.append spec
    | some u =>
      rw [act] at spec
      obtain ⟨b,moved,endPC,saved,val⟩ := spec
      have frame := v.after saved fi oj
      have ended : b.pos = b.limit := UInt64.toNat_inj.mp (endPC.trans frame.limit.symm)
      obtain ⟨t,move,rewound,next,payload⟩ := Repeat.rewind frame fi oj ended (by omega) width
        (by have := count.toNat_lt; omega) (by have := count.toNat_lt; omega) header
      rw [←concrete b (by rw [frame.depth]; omega)] at move
      have nextPath := path.append (moved.append (.more move (.done t)))
      have tail := ih (ord+1) (by omega) t nextPath rewound next
      simpa [payload,val] using tail

/-- Execute an entire physical REPEAT up to the parent resume header.
Every body visit can use its own temporary frame and ordinal slots. Each
revisit and the final pop pass through the imported C dispatch/helper. -/
theorem repeatInstruction (e : Effects σ) (call : Invoke σ) (d : Directory) (defn : Bool)
    (outer : List Nat) (wire : Bytes) {a : Machine σ} (parent : At outer ords ifs pos lim a) (floor : Nat) (base : floor ≤ a.depth.toNat)
    (count : UInt8) (body rest tail : Bytes) (u : σ) (ifsOk : ifs ≤ 32)
    (loopsOk : ords.length < 4) (width : body.length < 256)
    (fits : pos+3+body.length ≤ lim) (narrow : lim < 2^32)
    (move : ∀ c, materialize a tail (.ordinary (.loop count body rest)) (.loop u) = some c →
      guarded floor (step e call d defn outer wire) a = some (.more,c)) (run : Nat → σ → Option σ)
    (child : ∀ ord c, ord ≤ count.toNat →
      At outer (ord::ords) ifs (pos+3) (pos+3+body.length) c →
      Result (guarded floor (step e call d defn outer wire)) c (pos+3+body.length) (run ord c.payload)) :
    Result (guarded floor (step e call d defn outer wire)) a (pos+3+body.length)
      ((List.range (count.toNat+1)).foldlM (fun st ord => run ord st) u) := by
  obtain ⟨i,j,c,fi,oj,entered,v,pc,payload⟩ :=
    enterRepeat parent count body rest tail u ifsOk loopsOk width fits narrow
  have all := visits (fun _ => header e call d defn outer wire) (guarded floor (step e call d defn outer wire))
    (p := a) (fun s above => by rw [guarded, if_pos (Or.inl (by omega))]; rfl) parent i j fi oj (pos+3) body.length width fits narrow count run child count.toNat 0
    (by omega) c (.more (move c entered) (.done c)) pc v
  simpa only [payload, List.range_eq_range'] using all

end RegScript.CSource.ExecRange
