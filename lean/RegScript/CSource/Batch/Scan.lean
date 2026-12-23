import RegScript.CSource.Batch.Read

namespace RegScript.CSource.BatchRead
open ReleaseBatch (Arg Call Batch Result)
open BatchDecode (program program_eq)
open RestrictedC.Verifier.Batch (batchRules)

private def arguments (cursors : Nat) (memory : Bytes) : Nat → Reader → Option (List Arg × Reader)
  | 0, r => some ([],r)
  | n+1, r => do
    let (arg,next) ← argument cursors memory r
    let (tail,last) ← arguments cursors memory n next
    return (arg::tail,last)

private theorem arguments_bind {memory : Bytes} {sizeMax : Nat} {r : Reader}
    (live : r.Live memory sizeMax) (cursors n : Nat)
    {f : List Arg × Reader → Option α} {g : List Arg × Bytes → Option α}
    (step : ∀ args next, Reader.Live next memory sizeMax → f (args,next) = g (args,next.unread memory)) :
    (arguments cursors memory n r >>= f) =
      (ReleaseBatch.readArgs cursors n (r.unread memory) >>= g) := by
  induction n generalizing r f g with
  | zero => exact step [] r live
  | succ n ih =>
    rw [arguments,ReleaseBatch.readArgs]
    simp only [bind,Option.bind_assoc]
    apply argument_bind live cursors
    intro a t valid
    dsimp only
    apply ih valid
    intro tail last ok
    exact step (a::tail) last ok

/-- Read the declared arity after the ID, before classifying a call as a marker. -/
def afterId (arities : Bytes) (cursors : Nat) (memory : Bytes) (id : UInt8) (next : Reader) :
    Option (Call × Reader) := do
  let count ← arities[id.toNat]?
  let (args,last) ← arguments cursors memory (count.toNat - program.firstRegister) next
  return (⟨id.toNat,args⟩,last)

theorem afterId_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (arities : Bytes) (cursors : Nat) (id : UInt8)
    {f : Call × Reader → Option α} {g : Call × Bytes → Option α}
    (step : ∀ call next, Reader.Live next memory sizeMax →
      f (call,next) = g (call,next.unread memory)) :
    (afterId arities cursors memory id r >>= f) =
      (ReleaseBatch.record arities cursors (id::r.unread memory) >>= g) := by
  simp only [afterId,ReleaseBatch.record,bind,Option.bind_assoc]
  cases arities[id.toNat]? with
  | none => simp only [Option.bind_none]
  | some n =>
    simp only [Option.bind_some,program_eq,show batchRules.firstRegister = 0 from rfl,Nat.sub_zero]
    apply arguments_bind live
    intro args last ok
    exact step ⟨id.toNat,args⟩ last ok

def record (arities : Bytes) (cursors : Nat) (memory : Bytes) (r : Reader) :
    Option (Call × Reader) := do
  let (id,next) ← Reader.byte? memory r
  afterId arities cursors memory id next

theorem record_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (arities : Bytes) (cursors : Nat)
    {f : Call × Reader → Option α} {g : Call × Bytes → Option α}
    (step : ∀ call next, Reader.Live next memory sizeMax →
      f (call,next) = g (call,next.unread memory)) :
    (record arities cursors memory r >>= f) =
      (ReleaseBatch.record arities cursors (r.unread memory) >>= g) := by
  simp only [record,bind,Option.bind_assoc]
  refine (Reader.byte_bind live (g := fun p =>
    ReleaseBatch.record arities cursors (p.1::p.2) >>= g) ?_).trans
    (by cases r.unread memory <;> rfl)
  exact fun id _ valid => afterId_bind valid _ _ id step

/-- The end byte has meaning only in the ID position. Arguments consume
their entire fields, including any embedded ff bytes. -/
def scan (arities : Bytes) (cursors : Nat) (marker : Nat → Bool) (memory : Bytes) :
    Nat → Reader → Option (Result (List Call))
  | 0, _ => none
  | fuel+1, r => do
    let (id,next) ← Reader.byte? memory r
    if id = 255 then return .parsed [] (next.unread memory)
    let (call,last) ← afterId arities cursors memory id next
    if marker call.id then return .marker
    return ReleaseBatch.prepend call (← scan arities cursors marker memory fuel last)

theorem scan_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (arities : Bytes) (cursors : Nat) (marker : Nat → Bool) (fuel : Nat) :
    scan arities cursors marker memory fuel r =
      ReleaseBatch.records arities cursors marker fuel (r.unread memory) := by
  induction fuel generalizing r with
  | zero => cases r.unread memory <;> rfl
  | succ n ih =>
    rw [scan]
    refine (Reader.byte_bind live (g := fun p =>
      ReleaseBatch.records arities cursors marker (n+1) (p.1::p.2)) ?_).trans
      (by cases r.unread memory <;> rfl)
    intro id t valid
    simp only [ReleaseBatch.records]
    by_cases stop : id = 255
    · simp [stop]
    · simp only [stop,if_false]
      apply afterId_bind valid
      intro call last hl
      simp only [ih hl]

def checked (arities banks : Bytes) (marker : Nat → Bool) (wire : Bytes) (r : Reader) :=
  scan arities banks.length marker wire (r.len-r.pos) r >>= ReleaseBatch.finish arities banks

theorem checked_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (arities banks : Bytes) (marker : Nat → Bool) :
    checked arities banks marker memory r =
      ReleaseBatch.read arities banks marker (r.unread memory) := by
  rw [checked,scan_eq live,ReleaseBatch.read,Reader.unread_length live]

end RegScript.CSource.BatchRead
