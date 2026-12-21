import RegScript.Nano.Control.ConditionByte
import RegScript.Nano.Mounted.Trace
import RegScript.Nano.Ordinary.Arguments

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame WalkArithmetic PresentedExecution TapeRefinement

private theorem readLanes (layout : Layout 128 m) (f : Frame m) (st : ReleaseMachine.State)
    (saved : layout.get f=fun i => (ExecMeter.encode (ExecMeter.ofState st)).getLsbD i.val) :
    ExecMeter.unpack (bits (layout.get f))=ExecMeter.ofState st := by
  rw [saved]
  have word : bits (fun i : Fin 128 => (ExecMeter.encode (ExecMeter.ofState st)).getLsbD i.val)=ExecMeter.encode (ExecMeter.ofState st) :=
    BitVec.eq_of_getLsbD_eq fun k h => bits_at _ ⟨k,h⟩
  rw [word,ExecMeter.unpack_encode]

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

theorem ready (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (h : holds i refs os f st) (pos : Positioned (ports s extra) origin pc len os f) :
    Ready 64 RawSpend.cells ((MountedSeed.store s extra).get f) st os.head? :=
  ⟨h.1.values,readLanes (PresentedWalk.counters s 64 RawSpend.cells (workspace extra)) f st h.1.counters,pos.ordinal⟩

end RegScript.NanoBase.MountedTrace

namespace RegScript.NanoBase.ConditionLoad
open CandidateProbe OperandFrame PresentedWalk WalkArithmetic

def placed (s : PresentedFrame.Shape) (bs cs w pc : Nat) (f : Frame (size s bs cs w)) :=
  ((store s bs cs w).inside (StoreFrame.instructionLayout bs cs 1)).put f (fun k => f ((pins s bs cs w).bytes pc k))

theorem run_eq (s : PresentedFrame.Shape) (bs cs w pc : Nat) (f : Frame (size s bs cs w)) :
    run (loadByte s bs cs w 1 pc) f=some (placed s bs cs w pc f) :=
  Layout.load_all _ _ (outside_embedding _ _ _ (scanned_store s bs cs w)) _ f

theorem loaded (s : PresentedFrame.Shape) (bs cs w pc : Nat) (f : Frame (size s bs cs w)) (st : ReleaseMachine.State) (ord : Option Nat)
    (held : Ready bs cs ((store s bs cs w).get f) st ord) :
    let x := (store s bs cs w).get (placed s bs cs w pc f)
    Ready bs cs x st ord ∧ number x (StoreFrame.instructionByte bs cs 1)=(octet f ((pins s bs cs w).bytes pc)).toNat := by
  let row := StoreFrame.instructionLayout bs cs 1
  let v := fun k => f ((pins s bs cs w).bytes pc k)
  have read : (store s bs cs w).get (placed s bs cs w pc f)=row.put ((store s bs cs w).get f) v := by simp [placed,row,v]
  dsimp only
  rw [read]
  refine ⟨WalkOrdinary.readyAfter bs cs 1 _ v st ord held,?_⟩
  change (bits (row.get (row.put _ v))).toNat=_
  rw [Layout.get_put];rfl

end RegScript.NanoBase.ConditionLoad
