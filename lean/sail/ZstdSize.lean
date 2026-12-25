import ZstdPrefix

/-! The direct size field uses Bitcoin CompactSize. Relate all three
  supported widths to the integer read by the native prefix parser. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Zstd.Native
open WordEncoding (Byte packCompact bytesLE)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def sizeField (n : Nat) := packCompact (BitVec.ofNat 64 n)

inductive SizeField (n : Nat) : List Byte → Prop where
  | short (tag : Byte) : n < 253 → tag.toNat = n → SizeField n [tag]
  | medium (a b : Byte) : 253 ≤ n → le16 a.toNat b.toNat = n → SizeField n [253,a,b]
  | long (a b c d : Byte) : 65536 ≤ n → le32 a.toNat b.toNat c.toNat d.toNat = n →
      SizeField n [254,a,b,c,d]

variable {n base : Nat} {field tail : List Byte}

theorem sizeField.shape (small : n ≤ 131072) : SizeField n (sizeField n) := by
  let x := BitVec.ofNat 64 n
  have value : x.toNat = n := Nat.mod_eq_of_lt (by omega)
  change SizeField n (packCompact x)
  unfold packCompact
  split
  · rename_i tiny
    have lt : x.toNat < 253 := tiny
    exact .short _ (by omega) (by simp only [BitVec.toNat_setWidth]; omega)
  rename_i big
  have ge : ¬x.toNat < 253 := big
  split
  · rename_i short
    have cap : x.toNat ≤ 65535 := short
    refine .medium _ _ (by omega) ?_
    rw [le16_eq (BitVec.isLt _)]
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  rename_i wide
  have hi : ¬x.toNat ≤ 65535 := wide
  rw [if_pos (show x ≤ 0xffffffff by change x.toNat ≤ 4294967295; omega)]
  refine .long _ _ _ _ (by omega) ?_
  rw [le32_eq (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _)]
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem SizeField.length (h : SizeField n field) : 1 ≤ field.length ∧ field.length ≤ 5 := by
  cases h <;> simp

theorem SizeField.parse (h : SizeField n field) (tail : List Byte) :
    prefixLength (field ++ tail) = some (n, tail) := by
  cases h with
  | short tag lt eq =>
    simp [prefixLength, RestrictedC.prefixProgram, guard, eq, lt, show n ≠ 255 by omega]
  | medium a b large eq =>
    change (do guard (253 ≤ le16 a.toNat b.toNat); return (le16 a.toNat b.toNat, tail)) = some (n, tail)
    rw [eq, guard, if_pos large]
    rfl
  | long a b c d large eq =>
    let val := le32 a.toNat b.toNat c.toNat d.toNat
    change (do guard (65536 ≤ val); return (val, tail)) = some (n, tail)
    unfold val
    rw [eq, guard, if_pos large]
    rfl

theorem SizeField.result (h : SizeField n field) (small : n ≤ 131072)
    (source : base ≠ 0) (nonempty : 0 < tail.length) :
    prefixResult base (field ++ tail) = if tail.length ≤ n then n else 0 := by
  have := h.length
  by_cases fits : (field ++ tail).length < maximum
  case neg =>
    rw [prefixResult, if_neg source, readPrefix, guard, if_neg fits]
    rw [List.length_append] at fits
    change ¬field.length+tail.length < 4000000 at fits
    rw [if_neg (by omega)]
    rfl
  have bits : RestrictedC.prefixProgram.tapeBits n slots page = 0 := by
    change (if 131072 < n then _ else 0) = _
    rw [if_neg (by omega)]
  have cap : n ≤ maximum := by change n ≤ 4000000; omega
  have flat : n ≤ slots * page := small
  rw [prefixResult, if_neg source, readPrefix, guard, if_pos fits, h.parse]
  change RVPrefix.value (finishPrefix n tail) = _
  by_cases pos : n ≠ 0
  case neg =>
    rw [show n = 0 by omega, if_neg (by omega)]
    rfl
  simp [finishPrefix, RVPrefix.value, bits, cap, pos, flat,
    RestrictedC.PrefixProgram.tapeBytes, show RestrictedC.prefixProgram.byteBits = 8 by rfl,
    guard, Nat.ne_of_gt nonempty]
  split <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
