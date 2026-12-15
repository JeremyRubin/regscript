import RegScript.CSourceValueFields
import RegScript.CSourceBaseValue
import RegScript.CValueOps

namespace RegScript.CSource.BaseValue
open VM MixedExec

def digits (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :
    Option (State σ) := do
  let (v, r) ← operand f e s ord s.code
  let (off, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  let (count, r) ← Reader.byte? e.program r
  guard (1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ 1 ≤ count.toNat ∧ count.toNat ≤ digitsBody.val ∧
    off.toNat + width.toNat * count.toNat ≤ 8 * v.length)
  let paid ← pay s count.toNat
  put e paid r dst ((List.range count.toNat).map fun i => fieldAt v (off.toNat + i*width.toNat) width)

theorem digits_eq (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (sized : Operand.Sized e.d)
    (ord : Option UInt8) (header sel off width count : UInt8) (family : header.toNat / 16 = 9)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = sel :: off :: width :: count :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (digits f e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header [sel,off,width,count] (view e s)) := by
  obtain ⟨_, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨ro, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨rw', live₃, rest₃⟩ := advance live₂ rest₂
  obtain ⟨rc, live₄, rest₄⟩ := advance live₃ rest₃
  unfold digits
  rw [operand_eq f e s sized ord good good.1 wire]
  cases lookup : (view e s).source (ord.map UInt8.toNat) sel with
  | none => simp [base, family, lookup]
  | some v =>
    simp only [Option.map_some, bind, Option.bind_some, ro, rw', rc, digitsBody]
    simp only [base, family, lookup, bind, Option.bind_some, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]
    by_cases geometry : 1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ 1 ≤ count.toNat ∧ count.toNat ≤ 64 ∧
        off.toNat + width.toNat * count.toNat ≤ 8 * v.length
    · simp only [guard, geometry, pure]
      have payLaw := pay_eq e s count.toNat good small
      cases paid : pay s count.toNat <;> rw [paid] at payLaw
      all_goals
        cases vm : (view e s).debit count.toNat <;> rw [vm] at payLaw
        all_goals cases payLaw
      case none.none.none => exact .none
      case some.some.some n m rel =>
        obtain ⟨_, fresh, rfl⟩ := rel
        have bytes := List.map_congr_left (l := List.range count.toNat) (fun i mem =>
          fieldAt_eq v (off.toNat + i * width.toNat) width geometry.1 geometry.2.1 (by
            have idx : i + 1 ≤ count.toNat := List.mem_range.mp mem
            have len := Nat.mul_le_mul_left width.toNat idx
            rw [Nat.mul_succ, Nat.mul_comm width.toNat i] at len
            exact Nat.le_trans (by omega) geometry.2.2.2.2))
        rw [bytes]
        exact put_eq e n _ _ _ fresh live₄ rest₄
    · simp [guard, geometry, failure]

end RegScript.CSource.BaseValue
