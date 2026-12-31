import Init.Data.BitVec.Bitblast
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
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [xor32, nand32, hi]
  cases a.toBitVec[i] <;> simp

theorem choose32_eq (a b c : UInt32) : choose32 a b c = (a &&& b) ^^^ ((~~~a) &&& c) := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [choose32, nand32, hi]
  cases a.toBitVec[i] <;> simp

theorem majority32_eq (a b c : UInt32) :
    majority32 a b c = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [majority32, xor32_eq, nand32, hi]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> simp

/-- At lane i the k-bit block ending there either generates a carry
or propagates one from the preceding block. Truncated subtraction
makes the incoming carry zero when the block reaches the low end. -/
private def Carries (a b : UInt32) (k : Nat) (gp : UInt32 × UInt32) : Prop :=
  ∀ i, i < 32 → BitVec.carry (i + 1) a.toBitVec b.toBitVec false =
    (gp.1.toBitVec.getLsbD i || gp.2.toBitVec.getLsbD i &&
      BitVec.carry (i + 1 - k) a.toBitVec b.toBitVec false)

private theorem carry_start (a b : UInt32) : Carries a b 1 (~~~(nand32 a b), a ^^^ b) := by
  intro i hi
  rw [BitVec.carry_succ]
  simp [nand32]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> simp

private theorem carry_double {a b : UInt32} (shift : UInt32) (h : shift.toNat < 32)
    {gp : UInt32 × UInt32} (hyp : Carries a b shift.toNat gp) :
    Carries a b (shift.toNat + shift.toNat) (carryStage shift gp) := by
  intro i hi
  rw [hyp i hi]
  simp [carryStage, nand32, hi, Nat.mod_eq_of_lt h]
  by_cases lower : i < shift.toNat
  · simp [lower, show i + 1 - shift.toNat = 0 by omega]
  · rw [show i + 1 - (shift.toNat + shift.toNat) = i - shift.toNat + 1 - shift.toNat by omega,
        show i + 1 - shift.toNat = (i - shift.toNat) + 1 by omega, hyp _ (by omega)]
    simp [lower, show i - shift.toNat < 32 by omega, Bool.and_or_distrib_left,
      Bool.or_assoc, Bool.and_assoc]

private theorem carry_finish {a b : UInt32} {gp : UInt32 × UInt32} (hyp : Carries a b 32 gp) :
    (a ^^^ b) ^^^ (gp.1 <<< 1) = a + b := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt32.toBitVec_add, BitVec.getLsbD_add hi]
  cases i with
  | zero => simp
  | succ i =>
    rw [hyp i (by omega)]
    simp [hi, show i + 1 - 32 = 0 by omega, show i < 32 by omega]

theorem add32_eq (a b : UInt32) : add32 a b = a + b := by
  simp only [add32, xor32_eq]
  have c1 := carry_double 1 (by decide) (carry_start a b)
  have c2 := carry_double 2 (by decide) c1
  have c4 := carry_double 4 (by decide) c2
  have c8 := carry_double 8 (by decide) c4
  have c16 := carry_double 16 (by decide) c8
  exact carry_finish c16

end RegScript.NanoBase
