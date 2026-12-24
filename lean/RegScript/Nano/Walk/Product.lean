import RegScript.Nano.Arithmetic.ProductWork

namespace RegScript.NanoBase.OperandFrame.ProductALU
open CandidateProbe ControlBranch

/-- Publish high first. Both writes run even if both destinations
are stack zero, or the low word overwrites the high register. -/
def emit (store : Layout (StoreFrame.size bs cs) m) (out : Layout PacketWidth m)
    (stack : 0<bs) (lo hi : Nat) : Plan m :=
  .branch (out.pin valid) (.branch (out.pin wide)
    (.seq (WalkValue.write store (out.inside high) stack hi)
      (WalkValue.write store (out.inside low) stack lo)) WalkValue.fail) WalkValue.fail

def operation (store : Layout (StoreFrame.size bs cs) m) (area : Layout width m)
    (short : 8≤bs) (fee : Fee m) (code : Fin 4 → BytePins m) (acc : Bool)
    (lo hi : Nat) : Plan m :=
  if hi<16 then .seq (fee.plan (if acc then 2 else 1))
    (.seq (evaluate acc store (ArithmeticCall.args bs cs short).left area code)
      (emit store (area.inside output) (by omega) lo hi))
  else WalkValue.fail

def plan (store : Layout (StoreFrame.size bs cs) m) (area : Layout width m)
    (short : 8≤bs) (fee : Fee m) (code : UlebSelect.BytePins m)
    (dst : Nat) (kind : UInt8) (pc len : Nat) : Plan m :=
  if len=1+ReleaseProduct.width kind then
    if kind=12 then .word (code (pc+2)) 255 fun hi =>
      operation store area short fee (fun i => code (pc+3+i.val)) true dst hi
    else operation store area short fee (fun i => code (pc+2+i.val)) false dst (kind.toNat%16)
  else WalkValue.fail

end RegScript.NanoBase.OperandFrame.ProductALU
