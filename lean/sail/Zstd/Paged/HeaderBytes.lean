import Zstd.Paged.CodedStreams

/-! Wire reads and suffix extraction agree with the same subspans
    of the original input RAM. No extra byte is required at EOF. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}


theorem readByte {i : Nat} (inside : i < (bytes m base n).size) :
    (bytes m base n)[i] = m (base + i) := by
  simp [bytes,ByteArray.getElem_eq_getElem_data]

theorem little {offset count : Nat} (room : offset+count ≤ n) :
    Zstd.little (bytes m base n) offset count = readLE m count (base+offset) := by
  induction count generalizing offset with
  | zero => rfl
  | succ count ih =>
    rw [Zstd.little,bytes.get _ _ _ _ (by omega),ih (by omega),readLE,Nat.add_assoc]

theorem le (m : RAM) (base n k : Nat) :
    Zstd.le (bytes m base n) 0 k =
      if k ≤ n then some (readLE m k base) else none := by
  by_cases enough : k ≤ n
  · simp only [Zstd.le,bytes.size,Nat.zero_add,guard,enough,↓reduceIte,pure,bind,Option.bind]
    rw [little (by omega),Nat.add_zero]
  simp [Zstd.le,bytes.size,guard,enough]

theorem extract {i j : Nat} (room : j ≤ n) :
    (bytes m base n).extract i j = bytes m (base + i) (j - i) := by
  have size : ((bytes m base n).extract i j).size = (bytes m (base + i) (j - i)).size := by
    rw [ByteArray.size_extract,bytes.size,bytes.size,Nat.min_eq_left room]
  apply ByteArray.ext
  apply Array.ext
  · exact size
  intro x lo hi
  rw [← ByteArray.getElem_eq_getElem_data,← ByteArray.getElem_eq_getElem_data,
    ByteArray.getElem_extract,readByte,readByte,Nat.add_assoc]

theorem slice (m : RAM) (base n off k : Nat) :
    Zstd.slice (bytes m base n) off k =
      if off+k ≤ n then some (bytes m (base+off) k) else none := by
  by_cases room : off+k ≤ n
  · simp only [Zstd.slice,bytes.size,guard,if_pos room,pure,bind,Option.bind]
    rw [extract room,Nat.add_sub_cancel_left]
  simp [Zstd.slice,bytes.size,guard,room]

theorem plainWidthEq (u : Registers) (m : RAM) :
    (if byte u m/4%4%2 = 0 then 1 else (byte u m/4%4+3)/2) = width u m := by
  have small : byte u m < 256 := read_fits _ 1 _
  exact (show ∀ b : Fin 256,
    (if b.val/4%4%2 = 0 then 1 else (b.val/4%4+3)/2) = plainWidth b.val by
      decide +kernel) ⟨byte u m,small⟩

theorem plainCount (u : Registers) (m : RAM) :
    readLE m (width u m) (u 11) / (if width u m = 1 then 8 else 16) = literalCount u m := by
  have := plainWidth.bounds (byte u m)
  change 1 ≤ width u m ∧ width u m ≤ 3 at this
  rcases (show width u m = 1 ∨ width u m = 2 ∨ width u m = 3 by omega) with h|h|h <;>
    simp [literalCount,h,pairLength,byte,readLE,Nat.add_assoc] <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
