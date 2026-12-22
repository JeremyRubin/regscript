import RegScript.CSource.Value.JoinBits
import RegScript.CSource.Value.Read
import RegScript.CSourceBaseValueSum
import RegScript.CValueJoinBits

namespace RegScript.CSource.BaseValue
open VM MixedExec

def joinBits (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (dst : Nat) : Option (State σ) := do
  let (high, r) ← operand f e s ord s.code
  let (low, r) ← operand f e s ord r
  guard (high.length ≤ ValueJoin.rules.high ∧ low.length ≤ ValueJoin.rules.low)
  let (shift, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  let word ← joinWord (readUint high) (readUint low) shift
  writeUint e s r dst word width

/-- Both source operands are borrowed from the same live store. The C
overflow checks, including its special shift of 64, preserve exactly the
values accepted by the VM's arbitrary-precision concatenation. -/
theorem joinBits_eq (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (sized : Operand.Sized e.d)
    (ord : Option UInt8) (header hs ls shift width : UInt8) (family : header.toNat / 16 = 4)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (wire : s.code.unread e.program = hs :: ls :: shift :: width :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (joinBits f e s ord (header.toNat % 16))
      (base e.ctx 0 (ord.map UInt8.toNat) header [hs,ls,shift,width] (view e s)) := by
  obtain ⟨_, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨_, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨readS, live₃, rest₃⟩ := advance live₂ rest₂
  obtain ⟨readW, live₄, rest₄⟩ := advance live₃ rest₃
  rw [joinBits, ValueJoin.fields]
  dsimp only
  rw [operand_eq f e s sized ord good good.1 wire]
  cases high : (view e s).source (ord.map UInt8.toNat) hs with
  | none => simp [base, family, high]
  | some a =>
    simp only [Option.map_some, bind, Option.bind_some]
    rw [operand_eq f e s sized ord good live₁ rest₁]
    cases low : (view e s).source (ord.map UInt8.toNat) ls with
    | none => simp [base, family, high, low]
    | some b =>
      simp only [Option.map_some, Option.bind_some]
      by_cases al : a.length ≤ 8 <;> by_cases bl : b.length ≤ 8
      all_goals try (solve | simp [base, family, high, low, al, bl, guard, failure])
      simp only [al, bl, and_self, guard, ↓reduceIte, pure, Option.bind_some, readS, readW]
      rw [joinWord_eq, readUint_eq _ al, readUint_eq _ bl]
      let n := (unsigned a <<< shift.toNat) + unsigned b
      by_cases sh : shift.toNat ≤ 64 <;> by_cases lo : unsigned b < 2^shift.toNat
      all_goals try (solve | simp [base, family, high, low, al, bl, sh, lo, guard, failure])
      by_cases bound : n < 2^64
      · have exactN : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' bound
        have finish := writeUint_eq e s _ (header.toNat % 16) n.toUInt64 width good live₄ rest₄
        rw [exactN] at finish
        dsimp [n] at bound finish
        by_cases w₁ : 1 ≤ width.toNat <;> by_cases w₈ : width.toNat ≤ 8
        all_goals simpa [base, family, high, low, al, bl, sh, lo, w₁, w₈, bound, guard, failure]
          using finish
      · by_cases w₈ : width.toNat ≤ 8
        · have cap : 256^width.toNat ≤ 2^64 := Nat.pow_le_pow_right (by decide : 0 < 256) w₈
          have overflow : ¬ n < 256^width.toNat := by omega
          dsimp [n] at bound overflow
          by_cases w₁ : 1 ≤ width.toNat
          all_goals simp [base, family, high, low, al, bl, sh, lo, bound, w₁, w₈, overflow, guard, failure]
        · dsimp [n] at bound
          simp [base, family, high, low, sh, lo, bound, w₈, guard, failure]

end RegScript.CSource.BaseValue
