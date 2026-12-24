import RegScript.Nano.Mounted.Call
import RegScript.Nano.Batch.Execution
import RegScript.Nano.Control.Control

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ReleaseControl TapeWalk TapeInvocation CandidateProbe MountedScan PresentedExecution WalkBatch

private abbrev cs := RawSpend.cells
abbrev batchPorts (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.batchPorts s 64 cs (workspace extra)
abbrev batchCode (i : Input s extra) := (registers s i.admission).bytes.toList

/-- The same retained directory supplies scan-time and execution-time
arity, result mask and cursor binding words. -/
structure CallRows (i : Input s extra) (f : Frame (M s extra)) : Prop where
  encoded : UlebSelect.Encoded (batchPorts s extra).bytes ((batchPorts s extra).source.get f) (batchCode i)
  arity : ∀ j : Fin 255, ∀ a, i.directory.arities[j.val]?=some a →
    readWord f ((batchPorts s extra).arity j)=a
  counts : ∀ j : Fin 64, ∀ b, i.directory.banks[j.val]?=some b →
    readWord f ((batchPorts s extra).counts j)=b.cursorCount
  mask : ∀ j : Fin 255, ∀ v,i.directory.returns[j.val]?=some v →
    f ∘ WalkBatch.mask (batchPorts s extra) j = fun r => v.testBit r.val

theorem callRows (i : Input s extra) (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (value : i.directory=plan.materialize (live.map UInt8.toFin))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s i.admission) (plan,cost))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (h : holds i refs os f st) :
    CallRows i f := by
  obtain ⟨_,_,record⟩ := h.1.record
  have port (r : DirectoryMachine.Row) :
      readWord f (PresentedWalk.word s 64 cs (workspace extra) r).pin=DirectoryMachine.val (registers s i.admission) r := by
    have physical := MountedMain.onFrame s 64 cs (workspace extra) f r
    rw [record.2] at physical
    exact physical
  constructor
  · intro j bound bit
    have byte := TapeBytes.byte s 64 cs (workspace extra) f i.admission record.2 j (by simpa [batchCode] using bound)
    exact (octet_at f _ bit).symm.trans (congrArg (fun b : UInt8 => b.toBitVec.getLsbD bit.val) byte)
  · intro j a found
    rw [value] at found
    have active : j.val < (plan.descriptors.map ReleaseDirectory.Descriptor.arity).length :=
      (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_map] at active
    exact (port (DirectoryMachine.arityRow j)).trans (Option.some.inj ((report.arities j active).symm.trans found))
  · intro j b found
    rw [value] at found
    have active : j.val<plan.banks.length := (List.getElem?_eq_some_iff.mp found).choose
    have equal := Option.some.inj (found.symm.trans (report.descriptors j active))
    subst b
    exact port (DirectoryMachine.bankRow j 4)
  · intro j v found
    rw [value] at found
    have active : j.val < (plan.descriptors.map ReleaseDirectory.Descriptor.returns).length :=
      (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_map] at active
    have result := (port (DirectoryMachine.returnsRow j)).trans (Option.some.inj ((report.returns j active).symm.trans found))
    funext r
    rw [←result]
    exact (bits_at (fun k => f ((batchPorts s extra).returns j k)) ⟨r.val,by omega⟩).symm

theorem validRows (i : Input s extra) (live : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (value : i.directory=plan.materialize (live.map UInt8.toFin))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost)) :
    BatchPolicy.Valid i.directory := by
  rw [value]
  apply Control.valid (program := live) (cost := cost)
  rw [ReleaseDirectory.parse,← DirectorySpans.parse_eq,← DirectoryPosition.parse_eq,parsed]
  rfl

end RegScript.NanoBase.MountedTrace
