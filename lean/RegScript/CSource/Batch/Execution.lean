import RegScript.ReleaseBatch
import RegScript.CSource.Batch.Scan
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
    (st : σ) (arg : Arg) : Option σ := do
  let (value, st) : Bytes × σ ← match arg with
    | .literal value => some (value, st)
    | .fromBank selector n => do
      let b ← banks[(selector - program.firstCursor)/2]?
      let (age, st) ← e.move selector n st
      let value ← e.peek b.toNat age st
      pure (value, st)
  let cost := program.argumentBase + unitsProgram.eval value.length program.argumentUnit
  let charged ← e.debit cost st
  e.write dest value charged

private theorem loadArgument_eq (e : Effects σ) (banks : Bytes) (dest : Nat)
    (st : σ) (arg : Arg) :
    loadArgument e banks dest st arg = load e banks dest st arg := by
  simp only [loadArgument, load, program_eq, show batchRules.argumentUnit = 8 from rfl,
    show batchRules.argumentBase = 1 from rfl, show batchRules.firstCursor = 1 from rfl, units8]
  cases arg <;> rfl

private def nativeArgs (e : Effects σ) (banks : Bytes) :
    Nat → Nat → Bytes → σ → Option (Bytes × σ)
  | 0, _, wire, st => some (wire, st)
  | count+1, dest, wire, st => do
    let (arg, rest) ← argument banks.length wire
    let st ← loadArgument e banks dest st arg
    nativeArgs e banks count (dest+1) rest st

private theorem nativeArgs_eq (e : Effects σ) (banks : Bytes) (count dest : Nat)
    (wire : Bytes) (st : σ) :
    nativeArgs e banks count dest wire st = wireArgs e banks count dest wire st := by
  induction count generalizing dest wire st with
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

private theorem field_id (id : UInt8) (tail : Bytes) :
    Reader.field Reader.byte? (id::tail) = some (id,tail) := by
  have h := Reader.byte_bind (Reader.start_live (id::tail))
    (f := fun p => some (p.1,p.2.unread (id::tail))) (g := some) (fun _ _ _ => rfl)
  rw [Reader.start_unread] at h
  exact h

/-- Interleave each load and write with the next argument read. An
empty argument list still dispatches before calling the routine. -/
private def nativeVisit (e : Effects σ) (arities banks : Bytes) (ordinal : Nat) :
    Nat → Bytes → σ → Option σ
  | _, [], st => some st
  | 0, _::_, _ => none
  | fuel+1, b::bs, st => do
    let (id, rest) ← Reader.field Reader.byte? (b::bs)
    let arity ← arities[id.toNat]?
    let st ← dispatch e st
    let (next, st) ← nativeArgs e banks (arity.toNat - program.firstRegister)
      program.firstRegister rest st
    let st ← e.call id.toNat ordinal st
    nativeVisit e arities banks ordinal fuel next st

private theorem nativeVisit_eq (e : Effects σ) (arities banks : Bytes) (ordinal fuel : Nat)
    (wire : Bytes) (st : σ) :
    nativeVisit e arities banks ordinal fuel wire st =
      wireVisit e arities banks ordinal fuel wire st := by
  induction fuel generalizing wire st with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons b tail =>
      simp only [nativeVisit, wireVisit, field_id, dispatch_eq, nativeArgs_eq, program_eq,
        batchRules, Nat.sub_zero, bind, pure, Option.bind_assoc, Option.bind_some, ih]

/-- Only the arities are charged here. The directory reserved and
initialized all cursor storage before the first instruction. -/
def nativeReplay (e : Effects σ) (arities banks wire : Bytes) (visits : Nat) (s : σ) : Option σ := do
  let start ← e.debit (unitsProgram.eval arities.length program.tableUnit) s
  (List.range' program.firstOrdinal visits).foldlM (fun state ordinal =>
    nativeVisit e arities banks ordinal wire.length wire state) start

theorem nativeReplay_eq (e : Effects σ) (arities banks wire : Bytes) (visits : Nat) (s : σ) :
    nativeReplay e arities banks wire visits s = replay e arities banks wire visits s := by
  simp only [nativeReplay, replay, nativeVisit_eq, program_eq, show batchRules.tableUnit = 8 from rfl,
    show batchRules.firstOrdinal = 0 from rfl, List.range_eq_range', units8]

/-- In execution mode deque_batch rereads only the frame metadata before
streaming the payload. The scan arm has already checked the same bytes. -/
def replayFrame (e : Effects σ) (routines : Nat) (banks wire : Bytes) (st : σ) :
    Option (σ × Bytes) := do
  let (raw,rest) ← nativeRaw routines wire
  return (← nativeReplay e raw.arities banks raw.payload raw.visits st,rest)

/-- The decoded frame pins both the body and its end. Replaying the raw
payload needs no second table check or materialized list of calls. -/
theorem admitted_eq (e : Effects σ) (st : σ) {routines : Nat}
    {banks wire rest : Bytes} {b : Batch} (ok : read routines banks wire = some (b,rest)) :
    replayFrame e routines banks wire st = (do return (← execute e b st,rest)) := by
  simp only [read,bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨raw,tail,frame,batch,admitted,rfl,rfl⟩ := ok
  simp only [Raw.decode,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at admitted
  obtain ⟨_,_,calls,parsed,rfl⟩ := admitted
  let batch : Batch := ⟨raw.visits,banks,raw.arities,calls⟩
  have replayed := replay_eq e batch raw.payload st parsed
  simp only [batch] at replayed
  simp only [replayFrame,nativeRaw_eq,frame,bind,Option.bind_some,nativeReplay_eq,replayed]

/-- For all inputs the scan followed by execution agrees with the
independent decoded schedule, including rejection before any effects. -/
theorem native_eq (e : Effects σ) (routines : Nat) (banks wire : Bytes) (st : σ) :
    (do let _ ← BatchRead.checked routines banks wire (Reader.start wire)
        replayFrame e routines banks wire st) = (do
      let (b,rest) ← read routines banks wire
      return (← execute e b st,rest)) := by
  rw [BatchRead.checked_eq (Reader.start_live wire),Reader.start_unread]
  cases ok : read routines banks wire with
  | none => rfl
  | some pair =>
    obtain ⟨b,rest⟩ := pair
    exact admitted_eq e st ok

end RegScript.ReleaseBatch
