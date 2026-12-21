import RegScript.Common

namespace RegScript.VM.CSigSite

@[export regscript_append_site_byte]
def appendByte (w : UInt32) (b : UInt8) : UInt32 := w * 256 + b.toUInt32

set_option maxRecDepth 4000 in
theorem word_correct (v : Bytes) (fits : v.length ≤ 4) :
    (v.foldl appendByte 0).toNat = unsigned v := by
  have aux (xs : Bytes) (w : UInt32) (digits : Nat) (hw : w.toNat < 256^digits)
      (limit : digits + xs.length ≤ 4) :
      (xs.foldl appendByte w).toNat = xs.foldl (fun n b => n * 256 + b.toNat) w.toNat := by
    induction xs generalizing w digits with
    | nil => rfl
    | cons b rest ih =>
      have hb := b.toNat_lt
      have bound : w.toNat * 256 + b.toNat < 256^(digits+1) := by
        rw [Nat.pow_succ]
        omega
      have count : digits + 1 ≤ 4 := by simp at limit; omega
      have fit : 256^(digits+1) ≤ 2^32 := Nat.pow_le_pow_right (by decide) count
      have nextWord : (appendByte w b).toNat = w.toNat * 256 + b.toNat := by
        simp [appendByte, UInt32.toNat_add, UInt32.toNat_mul,
          Nat.mod_eq_of_lt (show w.toNat * 256 < 2^32 by omega),
          Nat.mod_eq_of_lt (show w.toNat * 256 + b.toNat < 2^32 by omega)]
      simp only [List.foldl_cons]
      have tailBound : digits + 1 + rest.length ≤ 4 := by simp at limit; omega
      rw [ih (appendByte w b) (digits + 1) (nextWord ▸ bound) tailBound, nextWord]
  exact aux v 0 0 (by decide) (by simpa using fits)

end RegScript.VM.CSigSite
