import RegScript.Execute

namespace RegScript.VM.CPolicyCompact

/-- Width/length pair for a canonical cell CompactSize. The high byte is
needed only for tag 253; larger tags cannot encode a legal cell length. -/
@[export regscript_policy_compact_length]
def payloadLength (tag lo hi : UInt8) : UInt32 :=
  if tag < 253 then tag.toUInt32
  else
    let n := lo.toUInt32 + hi.toUInt32 * 256
    if tag == 253 && 253 ≤ n && n ≤ 520 then n else 521

private def compactCell (field : Bytes) : Option (Nat × Bytes) := do
  let (n, tail) ← readCompact field
  guard (n ≤ 520)
  return (n, tail)

private theorem smallPrefix (lo hi : UInt8) :
    (lo.toUInt32 + hi.toUInt32 * 256).toNat = lo.toNat + hi.toNat * 256 := by
  have a := lo.toNat_lt
  have b := hi.toNat_lt
  simp [UInt32.toNat_add, UInt32.toNat_mul, Nat.mod_eq_of_lt (show hi.toNat * 256 < 2^32 by omega),
    Nat.mod_eq_of_lt (show lo.toNat + hi.toNat * 256 < 2^32 by omega)]

theorem compact_short (tag : UInt8) (tail : Bytes) (h : tag < 253) :
    compactCell (tag :: tail) = some ((payloadLength tag 0 0).toNat, tail) := by
  have bound : tag.toNat ≤ 520 := by have := tag.toNat_lt; omega
  simp [compactCell, readCompact, payloadLength, h, bound, guard]

theorem compact_medium (lo hi : UInt8) (tail : Bytes) :
    compactCell (253 :: lo :: hi :: tail) =
      let n := (payloadLength 253 lo hi).toNat
      if n ≤ 520 then some (n, tail) else none := by
  have a := lo.toNat_lt
  have b := hi.toNat_lt
  have le : (253 : UInt32) ≤ lo.toUInt32 + hi.toUInt32 * 256 ↔ 253 ≤ lo.toNat + hi.toNat * 256 := by
    rw [UInt32.le_iff_toNat_le, smallPrefix]
    rfl
  have cap : lo.toUInt32 + hi.toUInt32 * 256 ≤ 520 ↔ lo.toNat + hi.toNat * 256 ≤ 520 := by
    rw [UInt32.le_iff_toNat_le, smallPrefix]
    rfl
  by_cases lower : 253 ≤ lo.toNat + hi.toNat * 256 <;>
    by_cases upper : lo.toNat + hi.toNat * 256 ≤ 520 <;>
    simp [compactCell, readCompact, littleEndian, payloadLength, le, cap, lower, upper,
      guard, failure, Alternative.failure, Nat.mul_comm 256] <;> omega

theorem compact_incomplete (lo : UInt8) :
    compactCell [] = none ∧ compactCell [253] = none ∧ compactCell [253,lo] = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem compact_large (tag : UInt8) (tail : Bytes) (h : 253 < tag) :
    compactCell (tag :: tail) = none := by
  have order := UInt8.lt_iff_toNat_lt.mp h
  have h1 : ¬ tag < 253 := by
    intro lt
    have := UInt8.lt_iff_toNat_lt.mp lt
    omega
  have h2 : tag ≠ 253 := by
    intro eq
    subst tag
    contradiction
  by_cases h3 : tag = 254
  all_goals
    simp [compactCell, readCompact, h1, h2, h3, guard, failure, Alternative.failure]
    split <;> simp_all <;> split <;> simp_all <;> omega

/-- Both operations decode the same length. CONST has an exact decoded
instruction boundary; ARG consumes the prefix and payload of the witness. -/
theorem const_policy (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (field : Bytes) (st : Machine) :
    policy ctx frame offset dst (0 :: field) st = (do
      let (n,v) ← compactCell field
      guard (v.length == n)
      (← st.debit (units n)).write dst v) := by
  simp only [policy, compactCell]
  cases readCompact field with
  | none => rfl
  | some p =>
    obtain ⟨n,v⟩ := p
    by_cases a : v.length = n <;> by_cases b : n ≤ 520 <;>
      simp [a,b,guard, failure, Alternative.failure]

theorem arg_policy (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (st : Machine) :
    policy ctx frame offset dst [1] st = (do
      let (n,stream) ← compactCell st.stream
      let (v,st) ← ({st with stream}).read n
      (← st.debit (units n)).write dst v) := by
  simp [policy, compactCell, Option.bind_assoc]

end RegScript.VM.CPolicyCompact
