import RegScript.ReleaseBatch
import RegScript.CSource.Batch.Scan
import RegScript.ChargePrograms

namespace RegScript.ReleaseBatch

open CSource
open CSource.BatchDecode (program program_eq)
open RestrictedC (unitsProgram units_eval)
open RestrictedC.Verifier.Batch (BatchRules DispatchStep batchRules)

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

/-- The outer header has already paid for a standalone dispatch. Consume
just one record and preserve the remaining bytes for the caller. -/
def directArgs (e : Effects σ) (arities banks wire : Bytes) (st : σ) :
    Option (Bytes × σ) := do
  let (id,rest) ← Reader.field Reader.byte? wire
  let arity ← arities[id.toNat]?
  nativeArgs e banks (arity.toNat - program.firstRegister) program.firstRegister rest st

theorem directArgs_eq (e : Effects σ) (st : σ) {as banks wire rest : Bytes} {c : Call}
    (ok : record as banks.length wire = some (c,rest)) :
    directArgs e as banks wire st = (loadArgs e banks c.arguments 0 st).map (rest,·) := by
  cases wire with
  | nil => contradiction
  | cons id tail =>
    simp only [record,bind,Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨arity,found,args,_,parsed,rfl,rfl⟩ := ok
    simp only [directArgs,field_id,bind,Option.bind_some,found,nativeArgs_eq,program_eq,
      show batchRules.firstRegister = 0 from rfl,Nat.sub_zero]
    exact wireArgs_eq e banks _ _ _ _ _ st parsed

/-- Interleave each load and write with the next argument read. An
empty argument list still dispatches before calling the routine. -/
private def nativeVisit (e : Effects σ) (arities banks : Bytes) :
    Nat → Bytes → σ → Option (σ × Bytes)
  | _, [], _ | 0, _::_, _ => none
  | fuel+1, b::bs, st => do
    let (id, rest) ← Reader.field Reader.byte? (b::bs)
    if id = 255 then return (st,rest)
    let arity ← arities[id.toNat]?
    let st ← dispatch e st
    let (next, st) ← nativeArgs e banks (arity.toNat - program.firstRegister)
      program.firstRegister rest st
    let st ← e.call id.toNat st
    nativeVisit e arities banks fuel next st

private theorem nativeVisit_eq (e : Effects σ) (arities banks : Bytes) (fuel : Nat)
    (wire : Bytes) (st : σ) :
    nativeVisit e arities banks fuel wire st = wireVisit e arities banks fuel wire st := by
  induction fuel generalizing wire st with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons b tail =>
      simp only [nativeVisit, wireVisit, field_id, dispatch_eq, nativeArgs_eq, program_eq,
        batchRules, Nat.sub_zero, bind, pure, Option.bind_assoc, Option.bind_some, ih]

/-- Once preflight has required a first record, replay through the terminator.
Each invocation inherits the caller's lexical depths and loop ordinal. -/
def replayFrame (e : Effects σ) (arities banks wire : Bytes) (st : σ) :=
  nativeVisit e arities banks wire.length wire st

theorem nativeReplay_eq (e : Effects σ) (arities banks wire : Bytes) (st : σ) :
    replayFrame e arities banks wire st = replay e arities banks wire st :=
  nativeVisit_eq e arities banks wire.length wire st

theorem admitted_eq (e : Effects σ) (st : σ) {as banks wire rest : Bytes}
    {marker : Nat → Bool} {b : Batch}
    (ok : read as banks marker wire = some (.parsed b rest)) :
    replayFrame e as banks wire st = (execute e b st).map (·,rest) := by
  rw [nativeReplay_eq]
  exact replay_eq e st ok

/-- A marker skips all effects. Otherwise a bounded byte reader followed by
streaming replay agrees with preflight and execution of the decoded calls. -/
theorem native_eq (e : Effects σ) (as banks : Bytes) (marker : Nat → Bool)
    (wire : Bytes) (st : σ) :
    (do match ← BatchRead.checked as banks marker wire (Reader.start wire) with
        | .marker => return Result.marker
        | .parsed _ _ =>
          let (t,rest) ← replayFrame e as banks wire st
          return Result.parsed t rest) = (do
      match ← read as banks marker wire with
      | .marker => return Result.marker
      | .parsed b rest => return Result.parsed (← execute e b st) rest) := by
  rw [BatchRead.checked_eq (Reader.start_live wire),Reader.start_unread]
  cases ok : read as banks marker wire with
  | none => rfl
  | some result =>
    cases result with
    | marker => rfl
    | parsed b rest =>
      simp only [bind,Option.bind_some,admitted_eq e st ok]
      cases execute e b st <;> rfl

end RegScript.ReleaseBatch
