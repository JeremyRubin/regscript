import RegScript.Nano.Transaction.TimelockOpcode
import RegScript.Nano.Meter.MeteredOperand
import RegScript.Nano.Presented.Execution
import RegScript.Nano.Control.LoopOrdinal

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe OperandFrame TransactionFields ReleaseMachine VM

set_option maxRecDepth 8192

/-- All four timelock instructions on the shared physical machine,
including the byte reader, source-dependent fee, canonical number and
transaction predicate. The mounted meter and store survive exactly as
reported by the imported policy operation. -/
theorem mounted_lock (s : PresentedFrame.Shape) (cells extra : Nat) (tx : RegScript.Host.Tx) (idx : UInt32)
    (inp : RegScript.Host.Input) (active : tx.inputs[idx.toNat]?=some inp)
    (raw : Layout (total (shape tx)*8) (PresentedExecution.workspace extra))
    (work : Layout width (PresentedExecution.workspace extra)) (different : before raw work)
    {ann : Option Nat} (leaf : Fin 32 → BytePins (PresentedExecution.Machine s cells extra))
    (annex : Fin (ann.getD 0) → BytePins (PresentedExecution.Machine s cells extra))
    (mainSize : Fin 32 → Fin (PresentedExecution.Machine s cells extra))
    (here : Nat → Layout 32 (PresentedExecution.Machine s cells extra) → Plan (PresentedExecution.Machine s cells extra))
    (fallback : UInt8 → Nat → Nat → Plan (PresentedExecution.Machine s cells extra)) (h : UInt8) (family : h.toNat/16=11)
    (mode : CTimelock.Mode) (tag : UInt8) (pc : Nat) (f : Frame (PresentedExecution.Machine s cells extra))
    (host : ReleaseMachine.Host) (ords : List Nat) (dst : Nat) (offset : Nat) (st : State) (rest : Bytes)
    (code_ : st.code=mode.op::tag::rest) (room : st.remaining<2^32)
    (version : (host.context.version%(2^32)).toNat=tx.version.toNat) (time : host.context.lockTime=tx.lockTime)
    (seq_ : host.context.sequence=inp.sequence) :
    let span := PresentedExecution.workspace extra
    let p := PresentedExecution.ports s cells extra
    let ext := PresentedWalk.extension s 64 cells span
    let meter := PresentedWalk.counters s 64 cells span
    let r := ext.inside raw
    let w := ext.inside work
    let charge := fun t : State => fun i : Fin 128 => (ExecMeter.encode (ExecMeter.ofState t)).getLsbD i.val
    r.get f=encode tx idx →
    octet (p.source.get f) (p.code (pc+1))=mode.op → octet (p.source.get f) (p.code (pc+2))=tag →
    StoreHolds (StoreFrame.store 64 cells) (p.store.get f) st → meter.get f=charge st →
    (if p.store.get f (StoreFrame.ordinalPresent 64 cells) then some (number (p.store.get f) (StoreFrame.ordinal 64 cells)) else none)=ords.head? →
    Option.Rel (fun g (v : Unit × State) =>
      StoreHolds (StoreFrame.store 64 cells) (p.store.get g) v.2 ∧ meter.get g=charge v.2 ∧
      ∃ charged,MeterViews.Stable s 64 cells span f charged ∧ ∀ j,(valueRow w).localPin j=none → g j=charged j)
      (run (lower (plan p w r leaf annex (by decide) mainSize here fallback h pc 3)) f)
      (ReleaseMachine.sourcePolicy host ords offset dst st) := by
  dsimp only
  intro encoded cmd sel rep ledger ord
  let span := PresentedExecution.workspace extra
  let p := PresentedExecution.ports s cells extra
  let ext := PresentedWalk.extension s 64 cells span
  let r := ext.inside raw
  let w := ext.inside work
  let row := valueRow w
  let st' := {st with code:=rest}
  let fee := fun n => PresentedWalk.cost s 64 cells span n 0
  have away : before w p.store := fun i => PresentedWalk.extension_store s 64 cells span (work.pin i)
  have rowFree : before p.store row := before_symm _ _ (row_before w _ away)
  have keepRaw : before r row := fun i => off_row w _ (embedding_before ext _ _ different i)
  have value := WalkValue.metered_source s 64 cells span (by decide) row f st' tag ords.head? rowFree
    (ArithmeticCall.preservedStore rep _ rfl rfl) ord ledger room
  rw [correct,lock_gate _ _ _ _ _ _ _ _ _ _ _ _ _ _ family cmd sel,source_lock host ords offset dst st mode tag rest code_,WalkValue.source_bind]
  erw [WalkValue.source_fee s 64 cells span p.store row (by decide) tag.toNat (.action .skip) f]
  apply LoopOrdinal.bind value
  intro g v agree
  obtain ⟨operand,store,counters,charged,stable,safe⟩ := agree
  have preserved : r.get g=encode tx idx := by
    have same : r.get g=r.get charged := funext fun j => safe _ (keepRaw j)
    rw [same]
    change raw.get (ext.get charged)=_
    rw [MeterViews.external stable]
    exact encoded
  rw [check_payload tx idx r row g preserved mode,operand,lock_source tx idx inp active host.context version time seq_]
  cases CSource.PolicyExec.Timelock.evaluate mode host.context v.1 with
  | none => exact .none
  | some a => exact .some ⟨store,counters,charged,stable,safe⟩

end RegScript.NanoBase.WalkTransaction
