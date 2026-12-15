import RegScript.NanoGateTransfer
import RegScript.NanoWalkValue
import RegScript.NanoRowEncoding

set_option exponentiation.threshold 4200

namespace RegScript.NanoBase.WalkEncoding
open OperandFrame ControlBranch RowEncoding Std.Tactic.BVDecide

private def unary : Lean.RArray (PortProgram.Port Width) := .leaf ⟨Width,id⟩

def transfer (src dst : Layout Width m) (off : before src dst) (op : Op) (n : Nat) : Checked m :=
  let e := RowEncoding.build op (.var 0) n
  GateTransfer.checked src dst unary e off (fun f => e.eval (PortProgram.assign f unary)) (fun _ => rfl)

theorem transfer_eq (src dst : Layout Width m) (off : before src dst) (op : Op) (n : Nat) (f : Frame m)
    (size : (valueOf src f).length=n) :
    (run ((transfer src dst off op n).body ()) f).bind (fun g => RowEncoding.observe (CandidateProbe.bits (dst.get g))) =
      RowEncoding.result op (valueOf src f) := by
  rw [(transfer src dst off op n).correct]
  simp only [transfer,GateTransfer.checked,Option.bind_some,Layout.get_put]
  let a := PortProgram.assign (src.get f) unary
  let v := RowEncoding.build op (.var 0) n
  have sample (word : BitVec Width) : CandidateProbe.bits (fun i => word.getLsbD i.val)=word :=
    BitVec.eq_of_getLsbD_eq fun i hi => CandidateProbe.bits_at _ ⟨i,hi⟩
  change RowEncoding.observe (CandidateProbe.bits fun i => (v.eval a).getLsbD i.val)=_
  rw [sample]
  have eq : ValueProgram.read ((BVExpr.var 0 : ValueProgram.Row).eval a)=valueOf src f := ValueProgram.read_frame _
  rw [←eq,RowEncoding.build_eq _ _ _ _ (eq.symm ▸ size)]

private def tariff (op : Op) (input output : Nat) :=
  match op with
  | .compact => VM.units output
  | .pack _ => VM.units (max 8 output)
  | .unpack _ => VM.units (max 8 input)

private def kernel (st : Layout (StoreFrame.size bs cs) m) (src out : Layout Width m) (off : before src out)
    (short : 8≤bs) (fee : Nat → Body m) (dst : Nat) (op : Op) (n : Nat) : Plan m :=
  (.checked (transfer src out off op n) : Plan m).seq
    (.branch (out.pin ⟨0,by decide⟩) (.word (rowSize out.pin) 9 fun size =>
      (.action (fee (tariff op n size)) : Plan m).seq (WalkValue.write st out (by omega) dst)) WalkValue.fail)

def plan (st : Layout (StoreFrame.size bs cs) m) (src out : Layout Width m) (off : before src out)
    (short : 8≤bs) (fee : Nat → Body m) (code : UlebSelect.BytePins m) (dst k pc len : Nat) : Plan m :=
  if len=(if k=0x2c then 3 else 4) then .word (code (pc+2)) 255 fun sel =>
    WalkValue.source st src short fee sel (.word (rowSize src.pin) 9 fun n =>
      let run := kernel st src out off short fee dst
      if k=0x2c then run .compact n else
        .word (code (pc+3)) 2 fun fmt =>
          let f := if fmt=0 then Format.signed else if fmt=1 then Format.little else Format.big
          if k=0x2d then run (.unpack f) n else if k=0x2e then run (.pack f) n else WalkValue.fail)
  else WalkValue.fail

end RegScript.NanoBase.WalkEncoding
