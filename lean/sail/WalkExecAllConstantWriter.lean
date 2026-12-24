import WalkExecAllWriteCall
import WalkExecAllConstantModel
import WalkExecAllConstant
import WalkExecAllCells

/-! Common post-debit continuation for literal and string writes.
  The two callers supply different stack depths and return PCs. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

def WriteReturn (e : Main) (u : Registers) (m : RAM) (pc : Nat) :=
  ∀ {back r ok}, Batch.CallResult e.text e.domain back u pc r ok →
    WalkSpills e.v r m → (∀ i, u 2 ≤ i → i < e.v 2 → r i = m i) →
    AtStatus e.text e.domain back e.v e.caller e.pc r e.site e.owner (stepStatus ok.toNat)

def ConstantWriter (e : Main) (lengths storage : Nat) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (writer : Nat) :=
  ∀ {k pos b} {args rest : Bytes} {st s a z work calls cursor w m pc u p xs cost},
    Paid e (invariant e (Cells e lengths storage)) k pos b (args ++ rest)
      st s a z work calls cursor w →
    WriteCall e s u m writer pc (b.toNat%16) p xs →
    ReadStep e.v m z →
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      (bodyCost (Batch.unitCost work) cost) (calls+1) (k.reader e.dir (pos+1+args.length) rest) [] →
    (e.v 2-704 ≤ u 2 ∧ u 2+40 ≤ e.v 2) →
    (xs.length ≠ 0 → (e.addr ≤ p ∧ p+xs.length ≤ e.addr+e.bytes.length) ∨
      (e.caller 11 ≤ p ∧ p+xs.length ≤ e.caller 11+e.program.length)) →
    xs.length ≤ 520 → cost ≤ (dispatchState st).remaining →
    WriteReturn e u m pc →
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue {dispatchState st with remaining := (dispatchState st).remaining-cost} b xs)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
