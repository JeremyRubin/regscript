import Std.Tactic.BVDecide
import RegScript.Nano.Base

/-! Each bit of a packed NAND is one NanoBase instruction. Shifts and
rotations select wires. Packing evaluates 32 independent lanes at once. -/
namespace RegScript.NanoBase

def nand32 (a b : UInt32) := ~~~(a &&& b)

theorem nand32_lane (a b : UInt32) (i : Fin 32) :
    (nand32 a b).toBitVec.getLsbD i =
      ((run (.nand 2 0 1) (fun r : Fin 3 =>
        if r = 0 then a.toBitVec.getLsbD i else b.toBitVec.getLsbD i)).map
        (fun out => out 2)).getD false := by
  simp [nand32, run, i.isLt, Bool.not_and]

def xor32 (a b : UInt32) : UInt32 :=
  let t := nand32 a b
  nand32 (nand32 a t) (nand32 b t)

def choose32 (a b c : UInt32) := nand32 (nand32 a b) (nand32 (nand32 a a) c)

def majority32 (a b c : UInt32) := nand32 (nand32 a b) (nand32 (xor32 a b) c)

@[inline] private def carryStage (shift : UInt32) (carry : UInt32 × UInt32) :=
  let (gen, prop) := carry
  (nand32 (nand32 gen gen) (nand32 prop (gen <<< shift)),
   ~~~(nand32 prop (prop <<< shift)))

/-- Each stage doubles the distance from which a carry can reach a lane. -/
def add32 (a b : UInt32) : UInt32 :=
  let p := xor32 a b
  let c1 := carryStage 1 (~~~(nand32 a b), p)
  let c2 := carryStage 2 c1
  let c4 := carryStage 4 c2
  let c8 := carryStage 8 c4
  let c16 := carryStage 16 c8
  xor32 p (c16.1 <<< 1)

theorem xor32_eq (a b : UInt32) : xor32 a b = a ^^^ b := by
  unfold xor32 nand32
  bv_decide

theorem choose32_eq (a b c : UInt32) : choose32 a b c = (a &&& b) ^^^ ((~~~a) &&& c) := by
  unfold choose32 nand32
  bv_decide

theorem majority32_eq (a b c : UInt32) :
    majority32 a b c = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  unfold majority32 xor32 nand32
  bv_decide

theorem add32_eq (a b : UInt32) : add32 a b = a + b := by
  simp [add32, carryStage, xor32_eq, nand32]
  bv_decide

end RegScript.NanoBase
