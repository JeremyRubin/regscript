import ZstdSize

/-! CompactSize has a unique encoding at each supported width.
    Invert the complete native length reader, including the two
    extended forms, to recover the exact bytes at the public entry. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)
open Zstd.Native

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cap base : Nat} {input field body : List Byte}

private theorem SizeField.canonical (h : SizeField cap field) (small : cap ≤ 131072) :
    field = sizeField cap := by
  have code := sizeField.shape small
  generalize sizeField cap = other at code ⊢
  have two (a b : Byte) : le16 a.toNat b.toNat = a.toNat+256*b.toNat := le16_eq a.isLt _
  have four (a b c d : Byte) : le32 a.toNat b.toNat c.toNat d.toNat =
      a.toNat+256*b.toNat+65536*c.toNat+16777216*d.toNat :=
    le32_eq a.isLt b.isLt c.isLt _
  cases h <;> cases code <;> simp [two,four,← BitVec.toNat_inj] at * <;> omega

theorem sizeField.ofParsed (small : cap ≤ 131072)
    (read : prefixLength input = some (cap,body)) :
    input = sizeField cap ++ body := by
  cases input with
  | nil => contradiction
  | cons tag rest =>
    change (do
      guard (tag.toNat ≠ 255)
      if tag.toNat < 253 then return (tag.toNat, rest)
      extendedSize (if tag.toNat = 253 then RestrictedC.prefixProgram.short
        else RestrictedC.prefixProgram.long) rest) = some (cap,body) at read
    rw [guard] at read
    split at read
    case isFalse => contradiction
    by_cases short : tag.toNat < 253
    · rw [if_pos short] at read
      obtain ⟨val,eq⟩ := Prod.mk.inj (Option.some.inj read)
      rw [← (SizeField.short tag (by omega) val).canonical small,eq]
      rfl
    rw [if_neg short] at read
    by_cases medium : tag.toNat = 253
    · rw [if_pos medium] at read
      change extendedSize RestrictedC.prefixProgram.short rest = some (cap,body) at read
      match rest with
      | [] | [_] => contradiction
      | a::b::xs =>
        let n := le16 a.toNat b.toNat
        change (do guard (253 ≤ n); return (n,xs)) = some (cap,body) at read
        rw [guard] at read
        split at read
        case isFalse => contradiction
        obtain ⟨val,eq⟩ := Prod.mk.inj (Option.some.inj read)
        rw [← (SizeField.medium a b (by omega) val).canonical small,eq,
          show tag = 253 from BitVec.toNat_inj.mp medium]
        rfl
    rw [if_neg medium] at read
    change extendedSize RestrictedC.prefixProgram.long rest = some (cap,body) at read
    match rest with
    | [] | [_] | [_,_] | [_,_,_] => contradiction
    | a::b::c::d::xs =>
      let n := le32 a.toNat b.toNat c.toNat d.toNat
      change (do guard (65536 ≤ n); return (n,xs)) = some (cap,body) at read
      rw [guard] at read
      split at read
      case isFalse => contradiction
      obtain ⟨val,eq⟩ := Prod.mk.inj (Option.some.inj read)
      have long : tag.toNat = 254 := by have := tag.isLt; omega
      rw [← (SizeField.long a b c d (by omega) val).canonical small,eq,
        show tag = 254 from BitVec.toNat_inj.mp long]
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
