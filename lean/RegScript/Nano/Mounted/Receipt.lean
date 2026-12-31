import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Mounted.Trace
import RegScript.Nano.Raw.Receipt
import RegScript.Nano.Receipt.ReceiptOutput
import RegScript.Nano.Original.Debit

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe PresentedExecution PooledEntry

private theorem entryWord (v : BitVec 65) (paid : Receipt) (ok : EntryProgram.unpack v=some paid) :
    FinalReceipt.entryWord paid=v := by
  unfold EntryProgram.unpack at ok
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  unfold FinalReceipt.entryWord
  exact BitFacts.assemble _ valid

/-- A completed physical state publishes all seven source fields. The
entry debit is read from the authenticated scan and the four execution
lanes are read from the same final frame as the overflow bit. -/
theorem publicReceipt (i : Input s extra) (f : Frame (M s extra)) (st : ReleaseMachine.State) (paid : Receipt)
    (h : State i f st)
    (ok : EntryProgram.unpack (bits ((PresentedAdmission.receipt s).get i.admission))=some paid) :
    RawSpend.observation (PresentedExecution.receipt s RawSpend.cells extra) f =
      let r := ReleaseInterpreter.bodyReceipt paid st
      ⟨true,r.remaining,r⟩ := by
  obtain ⟨_,_,_,kept⟩ := h.record
  have budget : (PresentedWalk.receipt s 64 RawSpend.cells (workspace extra)).get f =
      (PresentedAdmission.receipt s).get i.admission := congrArg (PresentedAdmission.receipt s).get kept
  have counts : bits ((PresentedWalk.counters s 64 RawSpend.cells (workspace extra)).get f)=ExecMeter.encode (ExecMeter.ofState st) :=
    BitVec.eq_of_getLsbD_eq fun j bound => (bits_at _ ⟨j,bound⟩).trans (congrFun h.counters ⟨j,bound⟩)
  change FinalReceipt.observation (bits ((PresentedWalk.receipt s 64 RawSpend.cells (workspace extra)).get f))
    (bits ((PresentedWalk.counters s 64 RawSpend.cells (workspace extra)).get f)) (f (PresentedWalk.zero s 64 RawSpend.cells (workspace extra)))=_
  rw [budget,←entryWord _ paid ok,counts,h.overflow,←show decide (2^32≤st.remaining)=false from decide_eq_false (Nat.not_le_of_gt h.room)]
  exact FinalReceipt.observation_eq ..

/-- The physical port already included the directory charge. The
source verifier accumulates it at body exit. Both publish the same
receipt at every remaining balance reachable from the funded port. -/
theorem directoryReceipt (pre paid : Receipt) (cost : Nat) (st : ReleaseMachine.State)
    (funded : EntryProgram.directoryReceipt pre cost=some paid) (left : st.remaining≤paid.remaining.toNat) :
    ReleaseInterpreter.bodyReceipt paid st=ReleaseInterpreter.bodyReceipt pre st := by
  unfold EntryProgram.directoryReceipt at funded
  split at funded <;> try contradiction
  rename_i room
  cases funded
  have fit : (pre.remaining.toNat-cost).toUInt32.toNat=pre.remaining.toNat-cost :=
    UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) pre.remaining.toNat_lt)
  change st.remaining≤(pre.remaining.toNat-cost).toUInt32.toNat at left
  rw [fit] at left
  unfold ReleaseInterpreter.bodyReceipt
  congr 1
  change (pre.spent.toNat+cost).toUInt32+((pre.remaining.toNat-cost).toUInt32.toNat-st.remaining).toUInt32=_
  rw [fit]
  have total : pre.spent.toNat+cost+(pre.remaining.toNat-cost-st.remaining)=pre.spent.toNat+(pre.remaining.toNat-st.remaining) := by omega
  simpa only [UInt32.ofNat_add,UInt32.ofNat_toNat] using congrArg UInt32.ofNat total

end RegScript.NanoBase.MountedTrace
