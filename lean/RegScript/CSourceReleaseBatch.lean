import RegScript.ReleaseBatch
import RegScript.CSource.Batch.Read
import RegScript.ChargePrograms

namespace RegScript.ReleaseBatch

open CSource
open CSource.BatchDecode (program program_eq)
open RestrictedC (unitsProgram units_eval)
open RestrictedC.Verifier.Batch (BatchRules DispatchStep batchRules)

def nativeRaw (routines : Nat) := Reader.field (BatchRead.frame routines)

theorem nativeRaw_eq (routines : Nat) (wire : Bytes) :
    nativeRaw routines wire = readRaw routines wire := by
  have h := BatchRead.frame_bind (Reader.start_live wire) routines
    (f := fun p => some (p.1,p.2.unread wire)) (g := some) (fun _ _ _ => rfl)
  rw [Reader.start_unread] at h
  exact h.trans (by cases readRaw routines wire <;> rfl)

def argument (cursors : Nat) := Reader.field (BatchRead.argument cursors)

theorem argument_eq (cursors : Nat) (wire : Bytes) :
    argument cursors wire = readArg cursors wire := by
  have h := BatchRead.argument_bind (Reader.start_live wire) cursors
    (f := fun p => some (p.1,p.2.unread wire)) (g := some) (fun _ _ _ => rfl)
  rw [Reader.start_unread] at h
  exact h.trans (by cases readArg cursors wire <;> rfl)

private theorem delta_eq (n : Nat) : batchRules.delta n = delta n := by
  simp [BatchRules.delta, batchRules, delta, Nat.shiftRight_eq_div_pow]

private theorem units8 (n : Nat) : unitsProgram.eval n 8 = (n + 7) / 8 := by
  rw [units_eval, show n + 8 - 1 = n + 7 by omega]

private def loadArgument (e : Effects σ) (banks : Bytes) (dest : Nat)
    (ages : List Nat) (st : σ) (arg : Arg) : Option (List Nat × σ) := do
  let (value, cursors) : Bytes × List Nat ← match arg with
    | .literal value => some (value, ages)
    | .fromBank slot n => do
      let b ← banks[slot]?
      let old ← ages[slot]?
      let age := (old : Int) + program.delta n
      guard (0 ≤ age)
      let value ← e.peek b.toNat age.toNat st
      pure (value, ages.set slot age.toNat)
  let cost := program.argumentBase + unitsProgram.eval value.length program.argumentUnit
  let charged ← e.debit cost st
  return (cursors, ← e.write dest value charged)

private theorem loadArgument_eq (e : Effects σ) (banks : Bytes) (dest : Nat)
    (ages : List Nat) (st : σ) (arg : Arg) :
    loadArgument e banks dest ages st arg = load e banks dest ages st arg := by
  simp only [loadArgument, load, nextAge, delta_eq, program_eq, show batchRules.argumentUnit = 8 from rfl,
    show batchRules.argumentBase = 1 from rfl, units8]
  cases arg <;> rfl

private def nativeArgs (e : Effects σ) (banks : Bytes) :
    Nat → Nat → Bytes → List Nat → σ → Option (Bytes × List Nat × σ)
  | 0, _, wire, ages, st => some (wire, ages, st)
  | count+1, dest, wire, ages, st => do
    let (arg, rest) ← argument banks.length wire
    let (ages, st) ← loadArgument e banks dest ages st arg
    nativeArgs e banks count (dest+1) rest ages st

private theorem nativeArgs_eq (e : Effects σ) (banks : Bytes) (count dest : Nat)
    (wire : Bytes) (ages : List Nat) (st : σ) :
    nativeArgs e banks count dest wire ages st = wireArgs e banks count dest wire ages st := by
  induction count generalizing dest wire ages st with
  | zero => rfl
  | succ count ih => simp only [nativeArgs, wireArgs, argument_eq, loadArgument_eq, ih]

private def dispatch (e : Effects σ) (st : σ) : Option σ :=
  program.dispatch.foldlM (fun s step => match step with
    | .debit ticks => e.debit ticks s
    | .increment => some (e.dispatch s)) st

private theorem dispatch_eq (e : Effects σ) (st : σ) :
    dispatch e st = (do return e.dispatch (← e.debit 1 st)) := by
  rw [dispatch,program_eq]
  rfl

/-- Interleave each load and write with the next argument read. An
empty argument list still dispatches before calling the routine. -/
private def nativeVisit (e : Effects σ) (arities banks : Bytes) (ordinal : Nat) :
    Nat → Bytes → List Nat → σ → Option σ
  | _, [], _, st => some st
  | 0, _::_, _, _ => none
  | fuel+1, b::bs, ages, st => do
    let (id, rest) ← Reader.field Reader.word? (b::bs)
    let arity ← arities[id]?
    let st ← dispatch e st
    let (next, ages, st) ← nativeArgs e banks (arity.toNat - program.firstRegister)
      program.firstRegister rest ages st
    let st ← e.call id ordinal st
    nativeVisit e arities banks ordinal fuel next ages st

private theorem nativeVisit_eq (e : Effects σ) (arities banks : Bytes) (ordinal fuel : Nat)
    (wire : Bytes) (ages : List Nat) (st : σ) :
    nativeVisit e arities banks ordinal fuel wire ages st =
      wireVisit e arities banks ordinal fuel wire ages st := by
  induction fuel generalizing wire ages st with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons b tail =>
      simp only [nativeVisit, wireVisit, Reader.field_word, dispatch_eq, nativeArgs_eq, program_eq, batchRules, Nat.sub_zero,
        bind, pure, Option.bind_assoc, Option.bind_some, ih]

def nativeReplay (e : Effects σ) (arities banks wire : Bytes) (visits : Nat) (s : σ) : Option σ := do
  let start ← e.debit (unitsProgram.eval (arities.length + banks.length) program.tableUnit) s
  (List.range' program.firstOrdinal visits).foldlM (fun state ordinal => do
    let bytes := program.cursorBytes * banks.length
    let reset ← e.debit (unitsProgram.eval bytes program.resetUnit) state
    nativeVisit e arities banks ordinal wire.length wire
      (List.replicate banks.length program.resetWord) reset) start

theorem nativeReplay_eq (e : Effects σ) (arities banks wire : Bytes) (visits : Nat) (s : σ) :
    nativeReplay e arities banks wire visits s = replay e arities banks wire visits s := by
  simp only [nativeReplay, replay, nativeVisit_eq, program_eq, show batchRules.tableUnit = 8 from rfl,
    show batchRules.resetUnit = 8 from rfl, show batchRules.firstOrdinal = 0 from rfl,
    show batchRules.cursorBytes = 4 from rfl, show batchRules.resetWord = 0 from rfl,
    List.range_eq_range', units8]

/-- The scan validates the whole payload and checks available cursor
space before replay. Each visit gets an independent cursor array. -/
def scannedReplay (e : Effects σ) (routines banks free : Nat) (wire : Bytes) (st : σ) :
    Option (σ × Bytes) := do
  let (raw, rest) ← nativeRaw routines wire
  guard (raw.banks.length ≤ free / program.cursorBytes)
  guard (raw.arities.all (fun b => b.toNat ≤ cEnumValue! "RS_REGISTERS"))
  guard (raw.banks.all (fun b => b.toNat < banks))
  let _ ← records raw.arities raw.banks.length raw.payload.length raw.payload
  return (← nativeReplay e raw.arities raw.banks raw.payload raw.visits st, rest)

/-- For every instruction suffix and VM state, the C-style two-pass batch
handler has exactly the decoded semantics' acceptance, remaining code and
resulting state. Its enclosing walker supplies the live frame depths and
restores the outer ordinal. The callbacks implement the shared register
and bank storage and the execution of the chosen routine. -/
theorem native_eq (e : Effects σ) (routines banks free : Nat) (wire : Bytes) (st : σ) :
    scannedReplay e routines banks free wire st = (do
      let (b, rest) ← read routines banks free wire
      return (← execute e b st, rest)) := by
  unfold scannedReplay read
  simp only [nativeRaw_eq, nativeReplay_eq, program_eq, show batchRules.cursorBytes = 4 from rfl]
  cases rr : readRaw routines wire with
  | none => rfl
  | some pair =>
    obtain ⟨raw, rest⟩ := pair
    have room : raw.banks.length ≤ free/4 ↔ 4*raw.banks.length ≤ free := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), Nat.mul_comm]
    simp only [bind, Option.bind_some, Raw.decode, room]
    by_cases sizeOK : 4*raw.banks.length ≤ free <;>
      by_cases aritiesOK : raw.arities.all (fun b => decide (b.toNat ≤ 15)) <;>
      by_cases idsOK : raw.banks.all (fun b => decide (b.toNat < banks)) <;>
      simp [guard, sizeOK, aritiesOK, idsOK, failure]
    cases parsed : records raw.arities raw.banks.length raw.payload.length raw.payload with
    | none => rfl
    | some schedule =>
      let b : Batch := ⟨raw.visits, raw.banks, raw.arities, schedule⟩
      have eq := replay_eq e b raw.payload st parsed
      simpa [b] using congrArg (fun x : Option σ => x.bind (fun t => some (t, rest))) eq

end RegScript.ReleaseBatch
