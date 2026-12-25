import ZstdFseWidthCode
import RegScript.RVZstdLog

/-! Relate the inlined arithmetic to the existing floor-log proof. The
    loop hoists the four constants and otherwise uses the same operations. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def floorBits (op : Alu) (x : Nat) :=
  countBits op (op.plus 0x55555000 0x555) (op.plus 0x33333000 0x333)
    (op.plus 0x0f0f1000 (2^64-0xf1)) (op.plus 0x01010000 0x101) (spreadWord op x)

private theorem leaf (op : Alu) (r : Registers) :
    run op (load floorLog2Bytes 0) 35 0 r =
      (if r 10 ≥ op.plus 0 2 then .ret (floorBits op (r 10))
       else .ret (op.plus 0 0)) := by rfl

theorem widthBits_eq {x : Nat} (lo : 2 ≤ x) (hi : x < 2^31) :
    countBits rv 0x55555555 0x33333333 0x0f0f0f0f 0x01010101 (spreadWord rv x) = x.log2 := by
  have pos : 0 < x := by omega
  have fits : x < 2^32 := by omega
  let r : Registers := fun _ => 0
  have eq := RVZstd.call_floor_log2 r pos fits
  rw [call, leaf, Zstd.Native.floorLog2_eq pos fits] at eq
  have value : put (put r 10 (sx 32 x)) 11 (r 11) 10 = x := by
    change sx 32 x = x
    rw [sx, if_pos hi]
  rw [value, if_pos (show x ≥ rv.plus 0 2 from lo)] at eq
  exact eq

structure WidthMasks (w : Registers) : Prop where
  two : w 16 = 2
  pairs : w 7 = 0x55555555
  quads : w 28 = 0x33333333
  bytes : w 29 = 0x0f0f0f0f
  scale : w 31 = 0x01010101

def widthRegs (op : Alu) (w : Registers) (x : Nat) :=
  countRegs op (spreadRegs op (put w 11 x))

private theorem widthRegs.exact (op : Alu) (w : Registers) (x : Nat) :
    widthRegs op w x 22 = countBits op (w 7) (w 28) (w 29) (w 31) (spreadWord op x) := by rfl

theorem widthRegs.value {w : Registers} {x : Nat} (h : WidthMasks w)
    (lo : 2 ≤ x) (hi : x < 2^31) : widthRegs rv w x 22 = x.log2 := by
  rw [widthRegs.exact, h.pairs, h.quads, h.bytes, h.scale]
  exact widthBits_eq lo hi

theorem widthRegs.keep {i : Nat} (op : Alu) (w : Registers) (x : Nat)
    (a : i ≠ 11) (b : i ≠ 22) : widthRegs op w x i = w i := by
  simp only [widthRegs, countRegs, spreadRegs, spreadStep, put, a, b, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
