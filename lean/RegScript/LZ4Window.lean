import Std

namespace RegScript.LZ4Window

@[export regscript_lz4_literal_code]
def literalCode (token : UInt8) : UInt32 := (token / 16).toUInt32

@[export regscript_lz4_match_code]
def matchCode (token : UInt8) : UInt32 := (token % 16).toUInt32

@[export regscript_lz4_token]
def token (literals matchMinusFour : UInt32) : UInt8 :=
  let l := if literals ≤ 15 then literals else 15
  let m := if matchMinusFour ≤ 15 then matchMinusFour else 15
  (l * 16 + m).toUInt8

theorem token_codes (literals matchMinusFour : UInt32) :
    (literalCode (token literals matchMinusFour)).toNat = min literals.toNat 15 ∧
    (matchCode (token literals matchMinusFour)).toNat = min matchMinusFour.toNat 15 := by
  simp only [token, literalCode, matchCode, UInt32.le_iff_toNat_le, UInt32.reduceToNat]
  by_cases h : literals.toNat ≤ 15 <;> by_cases j : matchMinusFour.toNat ≤ 15 <;>
    simp [h, j, Nat.min_def, UInt32.toNat_add, UInt32.toNat_mul] <;> omega

/-- Check headroom before accumulating a continuation byte. The sentinel
lies outside any length in a RegScript program. -/
@[export regscript_lz4_extend]
def extend (len : UInt32) (byte : UInt8) (room : UInt32) : UInt32 :=
  if len ≤ room && byte.toUInt32 ≤ room - len then len + byte.toUInt32 else 0xffffffff

theorem extend_exact (len : UInt32) (byte : UInt8) (room : UInt32) :
    (extend len byte room).toNat =
      if len.toNat + byte.toNat ≤ room.toNat then len.toNat + byte.toNat else 4294967295 := by
  have bound := room.toNat_lt
  by_cases h : len ≤ room
  · have residue := UInt32.toNat_sub_of_le _ _ h
    by_cases fits : byte.toUInt32 ≤ room - len
    · have exact : len.toNat + byte.toNat ≤ room.toNat := by
        have hb := UInt32.le_iff_toNat_le.mp fits
        simp only [UInt8.toNat_toUInt32, residue] at hb
        have := UInt32.le_iff_toNat_le.mp h
        omega
      simp [extend, h, fits, exact, UInt32.toNat_add,
        Nat.mod_eq_of_lt (show len.toNat + byte.toNat < 2^32 by omega)]
    · have exact : ¬ len.toNat + byte.toNat ≤ room.toNat := by
        have hb : ¬ byte.toNat ≤ room.toNat - len.toNat := by
          simpa only [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32, residue] using fits
        omega
      simp [extend, h, fits, exact]
  · have hn : ¬ len.toNat ≤ room.toNat := by simpa [UInt32.le_iff_toNat_le] using h
    have bad : ¬ len.toNat + byte.toNat ≤ room.toNat := by omega
    simp [extend, h, bad]

@[export regscript_lz4_valid_distance]
def validDistance (distance produced : UInt32) : UInt8 :=
  if distance != 0 && distance ≤ 16384 && distance ≤ produced then 1 else 0

theorem validDistance_iff (distance produced : UInt32) :
    validDistance distance produced = 1 ↔
      0 < distance.toNat ∧ distance.toNat ≤ 16384 ∧ distance.toNat ≤ produced.toNat := by
  have zero : distance = 0 ↔ distance.toNat = 0 := by exact UInt32.toNat_inj.symm
  simp [validDistance, UInt32.le_iff_toNat_le, zero, Nat.pos_iff_ne_zero]

end RegScript.LZ4Window
