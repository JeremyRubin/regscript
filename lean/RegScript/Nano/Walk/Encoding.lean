import RegScript.Nano.Control.GateTransfer
import RegScript.Nano.Walk.Value
import RegScript.Nano.Encoding.CodecLanes

set_option exponentiation.threshold 4200

namespace RegScript.NanoBase.WalkEncoding
open OperandFrame ControlBranch RowEncoding Std.Tactic.BVDecide

private def unary : Lean.RArray (PortProgram.Port Width) := .leaf ⟨Width,id⟩

private def evaluated (op : Op) (n : Nat) (f : Frame Width) : Option Bytes :=
  let xs := BankProgram.decodeRow 520 f
  if xs.length=n then packed op xs else
    observe ((build op (.var 0) n).eval (PortProgram.assign f unary))

private theorem evaluated_eq (op : Op) (n : Nat) (f : Frame Width) :
    evaluated op n f=observe ((build op (.var 0) n).eval (PortProgram.assign f unary)) := by
  let a := PortProgram.assign f unary
  have eq : ValueProgram.read ((BVExpr.var 0 : ValueProgram.Row).eval a)=BankProgram.decodeRow 520 f :=
    ValueProgram.read_frame f
  dsimp only [evaluated]
  split
  · rename_i size
    rw [packed_eq,RowEncoding.build_eq _ _ _ _ ((congrArg List.length eq).trans size),eq]
  · rfl

def transfer (src dst : Layout Width m) (off : before src dst) (op : Op) (n : Nat) : Checked m :=
  let e := RowEncoding.build op (.var 0) n
  let gates := GateTransfer.projected src dst unary (encodePin e) off
    (fun f => serialized (evaluated op n f)) (by intro f i;rw [evaluated_eq,encodePin_eq])
  let action : Checked m := {
    body := gates.body
    evaluate := fun f =>
      let bytes := evaluated op n (src.get f)
      some (dst.put f (serialized bytes))
    correct := gates.correct }
  action.withRegions [.layout dst] (by
    intro f g ran i miss
    cases ran
    have off : dst.localPin i = none := PinRegion.local_none (miss _ (by simp))
    simp [Layout.put,off])

/-- The circuit also specifies every destination pin, including the
presence bit for an invalid format and bits beyond the encoded value. -/
theorem transferState (src dst : Layout Width m) (off : before src dst) (op : Op)
    (n : Nat) (f : Frame m) (size : (valueOf src f).length=n) :
    (transfer src dst off op n).evaluate f=some (dst.put f (serialized (result op (valueOf src f)))) := by
  change some (dst.put f (serialized (if (valueOf src f).length=n then packed op (valueOf src f) else _)))=_
  rw [if_pos size,packed_eq]

theorem transfer_eq (src dst : Layout Width m) (off : before src dst) (op : Op) (n : Nat) (f : Frame m)
    (size : (valueOf src f).length=n) :
    (run ((transfer src dst off op n).body ()) f).bind (fun g => RowEncoding.observe (CandidateProbe.bits (dst.get g))) =
      RowEncoding.result op (valueOf src f) := by
  rw [(transfer src dst off op n).correct]
  change RowEncoding.observe (CandidateProbe.bits (dst.get (dst.put f (serialized (evaluated op n (src.get f))))))=_
  rw [Layout.get_put]
  change observe (CandidateProbe.bits (serialized (if (valueOf src f).length=n then packed op (valueOf src f) else _)))=_
  rw [if_pos size,packed_eq,serialized_eq]
  exact fun v h => Nat.le_trans (resultBound op _ v h) (by decide)

def tariff (op : Op) (input output : Nat) :=
  match op with
  | .compact => VM.units output
  | .pack _ => VM.units (max 8 output)
  | .unpack _ => VM.units (max 8 input)

def kernel (st : Layout (StoreFrame.size bs cs) m) (src out : Layout Width m) (off : before src out)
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
