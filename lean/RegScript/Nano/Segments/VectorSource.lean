import RegScript.Nano.Segments.HashArgs
import RegScript.Nano.Hashing.HashCharge
import RegScript.Nano.Mounted.Row
import RegScript.Nano.Operand.Bounds
import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Segments.SegmentEntry

namespace RegScript.NanoBase.WalkHashOps
open VM ReleaseMachine MountedTrace

def finishHash (dst : Nat) (digest : Bytes) (fuel calls blocks : Nat) (st : State) : Option State :=
  if fuel≤st.remaining then FramedPolicy.finish (ReleaseMachine.write dst digest (hashPaid st fuel calls blocks)) else none

theorem finishPaid (dst : Nat) (v : Bytes) (st : State) (empty : st.code=[]) :
    FramedPolicy.finish (ReleaseMachine.write dst v st)=(ReleaseMachine.write dst v st).map Prod.snd := by
  cases done_ : ReleaseMachine.write dst v st with
  | none => rfl
  | some q =>
    obtain ⟨⟨⟩,out⟩ := q
    have code := (congrArg State.code (writeFields _ _ _ _ done_)).trans empty
    simp [FramedPolicy.finish,code,guard]

theorem vectorSource (host : ReleaseMachine.Host) (auth : host.context.sha256=Hash.sha256) (os : List Nat)
    (off : Nat) (h field : UInt8) (tail tags : Bytes) (st : State) (family : h.toNat/16=1)
    (shape : HashArgs field tail tags) :
    ordinary host os off h (field::tail) st=
      (WalkSegments.limitedList os.head? 1024 tags.length {st with code:=tags}).bind fun q =>
        let v := q.1.flatten
        finishHash (h.toNat%16) ((Hash.sha256 v).take (field.toNat%32+1)) (Compute.blocks v.length+units q.1.length) 1 (Compute.blocks v.length) q.2 := by
  have kind : (ReleaseMachine.family h).val=1 := family
  have op : execute host os off h=ReleaseMachine.hashVector false host os.head? (h.toNat%16) := by
    simp [execute,kind,CSource.BaseExec.wire,baseTarget,CSource.HashExec.wire]
  rw [ReleaseMachine.ordinary,op]
  let current := {st with code:=tags}
  change FramedPolicy.finish ((ReleaseMachine.hashVector false host os.head? (h.toNat%16)) {st with code:=field::tail})=_
  simp only [ReleaseMachine.hashVector,CSource.ReleaseEffects.choose_eq,effects,bind,StateT.bind,pure,
    shape.decode st,Option.bind_some,CSource.ReleaseEffects.segmentList_eq,guard,Bool.false_eq_true,if_false]
  rw [WalkSegments.limitedList]
  change FramedPolicy.finish ((ReleaseMachine.segmentList os.head? tags.length current).bind _)=((ReleaseMachine.segmentList os.head? tags.length current).bind _).bind _
  cases result : ReleaseMachine.segmentList os.head? tags.length current with
  | none => rfl
  | some p =>
    obtain ⟨ps,t⟩ := p
    simp only [Option.bind_some]
    by_cases bytes : ps.flatten.length≤1024
    · simp only [if_pos bytes,Option.bind_some,StateT.pure,pure,guard,hashN,auth,Hash.sha256_length,hashCount,modify,modifyGet,finishHash]
      by_cases paid : (ps.flatten.length+72)/64+units ps.length≤t.remaining
      · simp only [ReleaseMachine.debit,blocks,Compute.blocks,paid,if_true,Option.bind_some]
        rfl
      · have rejected : debit (blocks ps.flatten.length+units ps.length) t=none :=
          if_neg (show ¬(blocks ps.flatten.length+units ps.length≤t.remaining) from paid)
        rw [rejected,Option.bind_none,if_neg (show ¬Compute.blocks ps.flatten.length+units ps.length≤t.remaining from paid)];rfl
    · simp only [if_neg bytes,Option.bind_none];rfl

end RegScript.NanoBase.WalkHashOps
