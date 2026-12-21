import RegScript.CSource.Batch.Read
import RegScript.CSourceDequeControl

namespace RegScript.CSource.BatchRead
open ReleaseBatch (Arg Raw Call Batch)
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

/-- In scan mode a call validates the ID and parses all operands, without
looking up bank contents or calling the routine. -/
def record (arities : Bytes) (cursors : Nat) (memory : Bytes) (r : Reader) :
    Option (Call × Reader) := do
  let (id,next) ← Reader.word? memory r
  let count ← arities[id]?
  let (args,last) ← arguments cursors memory (count.toNat - program.firstRegister) next
  return (⟨id,args⟩,last)

theorem record_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (arities : Bytes) (cursors : Nat)
    {f : Call × Reader → Option α} {g : Call × Bytes → Option α}
    (step : ∀ call next, Reader.Live next memory sizeMax →
      f (call,next) = g (call,next.unread memory)) :
    (record arities cursors memory r >>= f) =
      (ReleaseBatch.record arities cursors (r.unread memory) >>= g) := by
  simp only [record,ReleaseBatch.record,bind,Option.bind_assoc]
  apply Reader.u32_bind live
  intro id t valid
  dsimp only
  cases arities[id]? with
  | none => rfl
  | some n =>
    simp only [Option.bind_some,program_eq,show batchRules.firstRegister = 0 from rfl,Nat.sub_zero]
    apply arguments_bind valid
    intro args last ok
    exact step ⟨id,args⟩ last ok

def scan (arities : Bytes) (cursors : Nat) (memory : Bytes) : Nat → Reader → Option (List Call)
  | fuel, r => do
    if r.pos ≥ r.len then return []
    let fuel+1 := fuel | none
    let (call,next) ← record arities cursors memory r
    return call :: (← scan arities cursors memory fuel next)

theorem scan_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (arities : Bytes) (cursors fuel : Nat) :
    scan arities cursors memory fuel r =
      ReleaseBatch.records arities cursors fuel (r.unread memory) := by
  induction fuel generalizing r with
  | zero =>
    have len := Reader.unread_length live
    cases bs : r.unread memory <;> rw [bs] at len <;> simp at len
    · rw [scan,if_pos (by omega)] <;> first | rfl | simp
    · rw [scan,if_neg (by omega)] <;> first | rfl | simp
  | succ n ih =>
    have len := Reader.unread_length live
    cases bs : r.unread memory <;> rw [bs] at len <;> simp at len
    · rw [scan,if_pos (by omega)]; rfl
    · rw [scan,if_neg (by omega),ReleaseBatch.records,← bs]
      apply record_bind live
      intro c t valid
      dsimp only
      rw [ih valid]

def schedule (raw : Raw) :=
  scan raw.arities raw.banks.length raw.payload raw.payload.length (Reader.start raw.payload)

theorem schedule_eq (raw : Raw) : schedule raw =
    ReleaseBatch.records raw.arities raw.banks.length raw.payload.length raw.payload := by
  rw [schedule,scan_eq (Reader.start_live raw.payload),Reader.start_unread]

/-- Validate both tables before consulting arities or constructing the
call schedule. A payload reader cannot continue into the next opcode. -/
def validate (banks free : Nat) (raw : Raw) : Option Batch := do
  guard (raw.banks.length ≤ free / program.cursorBytes)
  guard (raw.arities.all (fun b => b.toNat ≤ DequeControl.registerCount))
  guard (raw.banks.all (fun b => b.toNat < banks))
  let calls ← schedule raw
  return ⟨raw.visits,raw.banks,raw.arities,calls⟩

theorem validate_eq (banks free : Nat) (raw : Raw) :
    validate banks free raw = raw.decode banks free := by
  have room : raw.banks.length ≤ free/4 ↔ 4*raw.banks.length ≤ free := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4),Nat.mul_comm]
  simp only [validate,program_eq,show batchRules.cursorBytes = 4 from rfl,room,
    show DequeControl.registerCount = 15 from rfl,schedule_eq,
    ReleaseBatch.Raw.decode]

def checked (routines banks free : Nat) (memory : Bytes) (r : Reader) :
    Option (Batch × Bytes) := do
  let (raw,next) ← frame routines memory r
  return (← validate banks free raw,next.unread memory)

theorem checked_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (routines banks free : Nat) :
    checked routines banks free memory r =
      ReleaseBatch.read routines banks free (r.unread memory) := by
  rw [checked,ReleaseBatch.read]
  apply frame_bind live routines
  intro raw next _
  simp only [validate_eq]

end RegScript.CSource.BatchRead
