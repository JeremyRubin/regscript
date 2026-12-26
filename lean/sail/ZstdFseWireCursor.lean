import ZstdFseLoopRead
import RegScript.ZstdWord

/-! An absolute bit position in the decoder input. The reservoir
    accounts for every bit between that position and the RAM cursor. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd

structure BitCursor (input : ByteArray) (base pos : Nat) (w : Registers) (m : RAM) : Prop where
  fits : base + input.size < 2^64
  left : w 9 ≤ input.size
  next : w 21 = base + (input.size - w 9)
  position : pos + w 30 = 8 * (input.size - w 9)
  cached : w 30 < 8
  bits : w 18 = bitRead input pos (w 30)
  bytes : ∀ i, i < w 9 → (m (w 21 + i)).toNat = byteAt input (input.size - w 9 + i)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
