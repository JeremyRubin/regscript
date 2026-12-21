import RegScript.CSource.Site.Decode
import RegScript.CSource.Site.Word

namespace RegScript.CSource.SignatureSite
open VM

set_option maxRecDepth 8192

theorem layout_eq (s : UInt8) : plan.layout s = decide (s = 0xfe ∨ s = 0xff) := by
  change (s.toNat == 255 || s.toNat == 254) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  rw [or_comm]
  exact or_congr (@UInt8.toNat_inj s 0xfe) (@UInt8.toNat_inj s 0xff)

theorem save_eq (s : UInt8) : plan.save s = decide (s = 0xfe) := by
  change (s.toNat == 254) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  exact @UInt8.toNat_inj s 0xfe

theorem register_eq (r : UInt8) : (!plan.badRegister r.toNat) = decide (r < 15) := by
  change (!decide (r.toNat ≥ 15)) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Nat.not_le]
  rfl

theorem divisor_eq : plan.divisor = 8 := by rfl

theorem representable (n : Nat) : (!plan.overflow n) = decide (n < 0xffffffff) := by
  change (!decide (n ≥ 0xffffffff)) = _
  apply Bool.eq_iff_iff.mpr
  simp

theorem bytes_eq (site : UInt32) : plan.pack site = bigEndian site.toNat 4 := by
  change [(site >>> 24).toUInt8,(site >>> 16).toUInt8,(site >>> 8).toUInt8,site.toUInt8] =
    [(site.toNat >>> 24).toUInt8,(site.toNat >>> 16).toUInt8,(site.toNat >>> 8).toUInt8,site.toNat.toUInt8]
  congr 1 <;> first | rfl | apply UInt8.toNat_inj.mp <;> simp [UInt32.toNat_shiftRight]

theorem length_eq (n : Nat) : (!plan.tooLong n) = decide (n ≤ 4) := by
  change (!decide (n > 4)) = _
  apply Bool.eq_iff_iff.mpr
  simp

theorem append_eq : plan.append = CSigSite.appendByte := by
  funext w b
  change (w <<< 8) ||| b.toUInt32 = w * 256 + b.toUInt32
  have low : b.toNat < 2^8 := b.toNat_lt
  have small : b.toNat < 2^32 := by omega
  have packed := congrArg (fun n => n % 2^32) (Nat.shiftLeft_add_eq_or_of_lt low w.toNat)
  simp only [Nat.or_mod_two_pow, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq] at packed
  apply UInt32.toNat_inj.mp
  simpa [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_add, UInt32.toNat_mul,
    Nat.shiftLeft_eq, Nat.mod_add_mod] using packed.symm

theorem scalar_eq (bytes : Bytes) (fits : bytes.length ≤ 4) :
    (bytes.foldl plan.append 0).toNat = unsigned bytes := by
  rw [append_eq,CSigSite.word_correct bytes fits]

end RegScript.CSource.SignatureSite
