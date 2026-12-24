import RegScript.Nano.Values.SliceRoute
import RegScript.Nano.Segments.FrameResult
import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Payload.Write
import RegScript.Nano.Storage.BorrowedRegions

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch MountedScan WalkFields

private abbrev cs := RawSpend.cells
private abbrev payload (s : PresentedFrame.Shape) (extra : Nat) := PresentedExecution.ports s cs extra

def programSize (s : PresentedFrame.Shape) (extra : Nat) (i : Fin 64) :=
  (payload s extra).source.pin ((PresentedScan.authenticated s).pin (PresentedFrame.programLengthPin s i))

theorem programSize_eq (i : Input s extra) (e : ReleaseHost.Envelope)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (input : DirectoryMachine.Input (registers s i.admission) (e.program.map UInt8.toFin))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st) :
    TapeInvocation.readWord f (programSize s extra) = e.program.length ∧
    e.program.length ≤ PresentedDirectory.capacity s := by
  obtain ⟨_,_,rec⟩ := old.1.record
  have size := input.size
  rw [List.length_map] at size
  have fits : e.program.length ≤ PresentedDirectory.capacity s := size ▸ input.fit
  have bound : e.program.length < 2^64 := by
    rw [size]
    exact Nat.lt_trans ((registers s i.admission).word DirectoryMachine.live).isLt (by decide)
  have read : TapeInvocation.readWord f (programSize s extra) = e.program.length := by
    have bitsEq : bits (fun j => f (programSize s extra j)) = BitVec.ofNat 64 e.program.length := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [bits_at _ ⟨j,hj⟩,BitVec.getLsbD_ofNat]
      simp only [hj,decide_true,Bool.true_and]
      have bit := PresentedFrame.length_bit s _ e auth ⟨j,hj⟩
      rw [←rec.2] at bit
      exact bit
    rw [TapeInvocation.readWord,bitsEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  exact ⟨read,fits⟩

theorem finishWrite (dst : Nat) (v : Bytes) (st : ReleaseMachine.State) (empty : st.code=[]) :
    FramedPolicy.finish (ReleaseMachine.write dst v st) = (ReleaseMachine.write dst v st).map Prod.snd := by
  simp only [FramedPolicy.finish,bind,pure,guard, failure,WalkPayload.frameResult,empty,List.isEmpty_nil,if_true]
  exact bind_pure_comp (m:=Option) Prod.snd _

/-- Program bytes come from the admitted directory buffer. The bound
comes from the envelope retained across every instruction. -/
theorem programRead (i : Input s extra) (regions : BorrowedRegions i) (e : ReleaseHost.Envelope)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (input : DirectoryMachine.Input (registers s i.admission) (e.program.map UInt8.toFin))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (empty : st.code=[]) (dst : Fin 16) (start n : Nat) (small : n≤520) :
    Option.Rel (holds i refs os)
      (eval (programSlice (payload s extra) (by decide) (programSize s extra)
        (PresentedDirectory.capacity s) dst start n) f)
      (if start+n≤e.program.length then
        FramedPolicy.finish (ReleaseMachine.write dst.val ((e.program.drop start).take n) st)
       else none) := by
  obtain ⟨_,_,rec⟩ := old.1.record
  have size := input.size
  rw [List.length_map] at size
  obtain ⟨read,fits⟩ := programSize_eq i e auth input refs os f st old
  rw [programSlice,TapeInvocation.selectWord _ _ _ _ _ read fits]
  split
  · rename_i room
    have pref : (registers s i.admission).bytes.toList.take e.program.length=e.program := by
      have eq := congrArg (List.map UInt8.ofFin) input.data
      simpa [DirectoryMachine.wire,List.map_map,Function.comp_def,size] using eq
    have wire := prefixAt s extra f i.admission rec.2 0 e.program.length e.program [] (by simpa using pref)
    let p := payload s extra
    have encoded : UlebSelect.Encoded p.code (p.source.get f) e.program := by
      intro j live b
      have byte : octet f ((ports s extra).bytes j) = e.program[j] := by simpa using wire j live
      exact (octet_at f _ b).symm.trans (congrArg (fun v : UInt8 => v.toBitVec.getLsbD b.val) byte)
    rw [finishWrite _ _ _ empty]
    exact payloadWrite i refs os f st old dst _ _ (LiteralRow.pins_eq _ _ _ encoded start n small room)
      (by simp;omega) (fun slot h => ⟨(regions.payload slot h).1,(regions.payload slot h).2.1⟩)
  · exact .none

end RegScript.NanoBase.MountedTrace
