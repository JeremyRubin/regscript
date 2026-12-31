import Lean.Util.CollectAxioms
import RegScript.Nano.Verifier
import RegScript.Nano.Raw.ActivePlan
import RegScript.Nano.Raw.Packed
import RegScript.CSource.Public.ActivePool
import RegScript.CSource.Physical.ActiveDiagnostic
import RegScript.Nano.Symbolic.Spend

/-! Check the *statement* exported by the release independently of its
proof. A proof about two implementations of an earlier grammar can pass
kernel replay while disagreeing with the authenticated public spend.
Check resident and scheduled receipts plus the compiled witness predicate.
Require both the 161 output pins and the public scalar verifier. -/

namespace RegScript
open CSource

/-- The caller supplies the admitted tick balance and the same path
service as the interpreter. Authentication uses the original witness.
Only the decoded length enters the execution charge. Compare in Nat so
that truncating a counter to UInt32 cannot establish agreement. -/
private def activeAgreement : Prop :=
  ∀ (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (paths : Fin tx.inputs.length → Option Extensions.TxGet.AuthenticatedPath) (ticks : UInt32),
    let actual : PooledEntry.Observation := BaseMode.active ZstdHost.decode tx idx witness paths ticks
    let execution : Option ReleaseMachine.State := do
      let input ← tx.inputs[idx.toNat]?
      let e ← ReleaseHost.authenticateWith ZstdHost.decode input.spent witness
      let item ← witness[1]?
      let control ← witness[2]?
      let spans : PooledEntry.Input := ⟨e.stream, e.program, item.length, control, e.annex⟩
      guard (spans.admissible ticks)
      ReleaseHost.execute tx idx e paths ticks.toNat
    match execution with
    | none => actual = ⟨false, 0, {}⟩
    | some s =>
      actual.ok = true ∧ actual.balance.toNat = s.remaining ∧
      actual.result.remaining.toNat = s.remaining ∧
      actual.result.spent.toNat + s.remaining = ticks.toNat ∧
      actual.result.dispatches.toNat = s.dispatched ∧
      actual.result.hashCalls.toNat = s.hashCalls ∧
      actual.result.hashBlocks.toNat = s.hashBlocks

/-- The compiled rows expose acceptance only. In particular an older
local executor must not replace the public one on the right. -/
private def activeRows : Prop :=
  ∀ (tx : Host.Tx) (idx : UInt32) (ticks : Nat)
    (paths : Fin tx.inputs.length → Option Extensions.TxGet.AuthenticatedPath)
    {decode : ReleaseHost.Decoder} {items : List Bytes} {e : ReleaseHost.Envelope},
    (tx.inputs[idx.toNat]?.bind fun input =>
      ReleaseHost.authenticateWith decode input.spent items) = some e →
    (NanoBase.Symbolic.Spend.compileRows tx idx paths e.program e.annex e.stream.length ticks).eval
      e.stream.toArray.toVector = some (ReleaseHost.execute tx idx e paths ticks).isSome

/-- Keep both ends of the source and Nano comparisons fixed as well.
The public spend obligation above has no workspace assumption. -/
private theorem residentAgreement (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32) :
    let base := BaseMode.active ZstdHost.decode tx idx witness paths ticks
    Public.activeResident env tx idx witness paths ticks = base ∧
    NanoBase.active ZstdHost.decode tx idx witness paths ticks = base ∧
    BaseMode.activeNanoFrame ZstdHost.decode tx idx witness paths ticks = base ∧
    BaseMode.activeNanoHash ZstdHost.decode tx idx witness paths ticks = base ∧
    base = if ((tx.inputs[idx.toNat]?).bind fun input =>
        ReleaseTransport.authenticate ZstdTransport.decode input.spent witness).any
        (fun resolved => resolved.schedule.isSome) then ReleasePublic.zero
      else Scheduled.active tx idx witness paths ticks := by
  refine ⟨Public.active_resident env available tx idx witness paths ticks,
    ?_, ?_, ?_, Scheduled.active_resident tx idx witness paths ticks⟩
  · rw [NanoBase.active_eq]
  · rw [BaseMode.activeNanoFrame_eq]
  · rw [BaseMode.activeNanoHash_eq]

private theorem scalarAgreement :
    NanoBase.RawSpend.Active.verify ZstdHost.decode = BaseMode.active ZstdHost.decode :=
  NanoBase.RawSpend.Active.verify_eq _

private theorem packedAgreement :
    NanoBase.RawSpend.Active.Packed.verify ZstdHost.decode = NanoBase.RawSpend.Active.verify ZstdHost.decode :=
  NanoBase.RawSpend.Active.Packed.verify_eq _

/-- The published receipt must use the native frame stack. Comparing
two recursive byte walkers alone would also give matching receipts. -/
private theorem nativeDriver (env : ReleaseVerifier.Environment)
    (ctx : Extensions.TxGet.Context) (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (i : PooledEntry.Input) (entry : PooledEntry.Receipt) :
    Public.activeBody env ctx schedule host i entry = (do
      if let some tape := schedule then
        let _ ← ExecutionReads.activeBody ctx host i.decoded i.stream entry.remaining.toNat
          (ExecutionReads.byteReader tape i.decoded.length) 0
      PhysicalBody.runNative ctx env.order env.workspace env.scratch host i.decoded i.stream entry) :=
  rfl

private theorem diagnosticAgreement (scratch : Driver.Scratch)
    (program : Bytes) (size : program.length ≤ 4000000) :
    Physical.ActiveWalk.Diagnostic.scan scratch program = ReleaseHost.scan program :=
  Physical.ActiveWalk.Diagnostic.scan_eq scratch program size

private theorem scheduledAgreement (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (initial : FourHNative.Memory) :
    Public.activeScheduled env initial = Scheduled.active :=
  Public.active_scheduled env available initial

private theorem transactionAgreement (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (initial : FourHNative.Memory) :
    Public.activeTransaction env initial = Scheduled.activeTransaction :=
  Public.active_transaction env available initial

open Lean Elab Command in
run_cmd do
  let required := [(`RegScript.Headline.base_active, ``activeAgreement),
                   (``NanoBase.Symbolic.Spend.rows_eq, ``activeRows)]
  for (name, claim) in required do
    let some (.thmInfo proof) := (← getEnv).find? name
      | logError m!"Missing {name}. Prove {claim.getString!} against ReleaseHost.execute."
        continue
    liftTermElabM do
      unless ← Meta.isDefEq proof.type (mkConst claim) do
        logError m!"{name} does not prove {claim.getString!} against ReleaseHost.execute."
  for thm in ``residentAgreement :: ``scheduledAgreement :: ``transactionAgreement ::
      ``diagnosticAgreement :: ``nativeDriver :: ``Physical.ActiveWalk.main_eq :: ``PhysicalBody.activeReport_eq ::
      ``PhysicalBody.runNative_eq :: ``packedAgreement :: ``scalarAgreement ::
      ``NanoBase.RawSpend.Active.program_eq ::
      ``NanoBase.RawSpend.Active.staged_program_eq ::
      required.map Prod.fst do
    unless (← getEnv).contains thm do continue
    for ax in ← collectAxioms thm do
      if [``propext, ``Classical.choice, ``Quot.sound].contains ax then continue
      logError m!"unexpected axiom {ax} in {thm}"

end RegScript
