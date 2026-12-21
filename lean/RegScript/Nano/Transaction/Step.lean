import RegScript.Nano.Raw.Selector
import RegScript.Nano.Raw.Signature
import RegScript.Nano.Transaction.Atoms
import RegScript.Nano.Control.DefinitionLocation
import RegScript.Nano.Admission.FundedSource

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace PresentedScan TapeWalk ControlBranch OperandFrame ReleaseControl WalkTransaction

/-- Discharge a parsed transaction-aware atom against the original
transaction, witness commitment and authenticated directory in either
main or an admitted routine. -/
theorem transactionStep (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (active : tx.inputs[idx.toNat]?=some input) (e : ReleaseHost.Envelope)
    (i : MountedTrace.Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (authenticated : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (p : DirectorySpans.Plan) (cost : Nat) (directory : i.directory=p.materialize (e.program.map UInt8.toFin))
    (report : DirectoryMachine.Reports (e.program.map UInt8.toFin) p.header (MountedScan.registers s i.admission) (p,cost))
    (parsed : DirectoryPosition.parse (e.program.map UInt8.toFin)=some (p,cost))
    (defs : Bool) (base : Nat) (main : defs=false → base=p.main.start)
    (call : Call (TransactionArm.M (shape tx) s)) (invoke : Invoke ReleaseMachine.State)
    (refs os) (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pc len count depth : Nat) (op : Atom) (origin : base≤pc)
    (order : defs=false → TapeRefinement.Ordered (ports s (TransactionArm.extra (shape tx))) refs)
    (target : AtomPath.Located i.directory defs base os pc op)
    (pos : TapeRefinement.Positioned (ports s (TransactionArm.extra (shape tx))) base pc len os f)
    (token : reader i pc len refs.length=.atom count op) (covered : TransactionAtom op) :
    let sh := shape tx
    let extra := TransactionArm.extra sh
    let span := TransactionArm.span sh
    let arms := PresentedWalk.arms s 64 cells span (by decide) (PresentedExecution.handlers s cells extra (handlers sh s))
    (∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells span) ∧
      before slot (PresentedWalk.store s 64 cells span) ∧ before slot (PresentedWalk.meter s 64 cells span)) →
    Option.Rel (holds i refs os) (eval (atom (ports s extra) arms defs call pc count refs depth) f)
      (runAtom (TapeInvocation.relative base (MountedRelease.atBase (hostFor tx idx input e) i.directory base)) invoke os depth pc st op) := by
  dsimp only;intro borrow
  let host := hostFor tx idx input e
  have version : (host.context.version%(2^32)).toNat=tx.version.toNat := by
    change ((tx.version.toNat : Int)%(2^32)).toNat=tx.version.toNat
    have := tx.version.toNat_lt;omega
  cases covered with
  | sighash h flag family =>
    change Option.Rel _ _ (ReleaseMachine.ordinary host os (base+(pc-base)) h [flag] st)
    rw [Nat.add_sub_of_le origin]
    exact signatureAtom s tx idx input active i ctx e authenticated refs os f st old base pc len count depth flag h family defs call token host
      (fun _ _ => rfl) borrow
  | lock h sel mode family =>
    exact selectorAtom s tx idx input active i ctx refs os f st old base pc len count depth mode sel h family
      defs call token pos host version rfl rfl borrow

end RegScript.NanoBase.RawSpend
