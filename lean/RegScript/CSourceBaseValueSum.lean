import RegScript.CSourceValueFields
import RegScript.CSourceBaseValue
import RegScript.CValueOps

namespace RegScript.CSource.BaseValue
open VM MixedExec

def writeUint (e : Env σ) (s : State σ) (r : Reader) (dst : Nat) (v : UInt64)
    (width : UInt8) : Option (State σ) := do
  guard (1 ≤ width.toNat ∧ width.toNat ≤ uintBody.val.1)
  let (rest, bytes) := uintLoop uintBody.val.2.toUInt64 width.toNat v
  guard (rest = 0)
  put e s r dst bytes

theorem writeUint_eq (e : Env σ) (s : State σ) (r : Reader) (dst : Nat) (v : UInt64)
    (width : UInt8) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (live : r.Live e.program sizeMax) {tail : Bytes} (wire : r.unread e.program = tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (writeUint e s r dst v width)
      (do
        guard (1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ v.toNat < 256^width.toNat)
        (view e s).write dst (bigEndian v.toNat width.toNat)) := by
  have h := uintLoop_eq width.toNat v
  have zero : (uintLoop 8 width.toNat v).1 = 0 ↔ v.toNat < 256 ^ width.toNat := by
    rw [← UInt64.toNat_inj, h.1]
    change _ / _ = 0 ↔ _
    simp [Nat.div_eq_zero_iff]
  unfold writeUint
  dsimp only [uintBody]
  change Option.Rel _ ((guard _ : Option Unit) >>= fun _ =>
    (guard ((uintLoop 8 width.toNat v).1 = 0) : Option Unit) >>= fun _ =>
      put e s r dst (uintLoop 8 width.toNat v).2) _
  rw [h.2]
  by_cases bounds : 1 ≤ width.toNat ∧ width.toNat ≤ 8
  · by_cases fits : v.toNat < 256 ^ width.toNat
    · simpa [guard, bounds, fits, zero, bounds.1, bounds.2] using
        put_eq e s r dst (bigEndian v.toNat width.toNat) good live wire
    · simp [guard, bounds, fits, zero, failure]
  · have impossible : ¬(1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ v.toNat < 256^width.toNat) :=
      fun h => bounds ⟨h.1, h.2.1⟩
    simp [guard, bounds, impossible, failure]

def sumAbs (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (dst : Nat) : Option (State σ) := do
  let (v, r) ← operand f e s ord s.code
  let (pivot, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  guard (v.length ≤ sumBody.val)
  let paid ← pay s v.length
  writeUint e paid r dst (sumLoop v pivot).toUInt64 width

theorem sumAbs_eq (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (sized : Operand.Sized e.d)
    (ord : Option UInt8) (header sel pivot width : UInt8) (family : header.toNat / 16 = 10)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = sel :: pivot :: width :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (sumAbs f e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header [sel,pivot,width] (view e s)) := by
  obtain ⟨_, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨p, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨w, live₃, rest₃⟩ := advance live₂ rest₂
  unfold sumAbs
  rw [operand_eq f e s sized ord good good.1 wire]
  cases found : (view e s).source (ord.map UInt8.toNat) sel with
  | none => simp [base, family, found]
  | some v =>
    rw [sumAbs_base _ _ _ _ _ _ _ _ family found]
    simp only [Option.map_some, bind, Option.bind_some, p, w, sumBody]
    by_cases bound : v.length ≤ 64
    · have payLaw := pay_eq e s v.length good small
      cases lhs : pay s v.length <;> rw [lhs] at payLaw
      all_goals
        cases rhs : (view e s).debit v.length <;> rw [rhs] at payLaw
        all_goals first | cases payLaw | skip
      case none.none.none =>
        simp [guard, bound, failure]
      case some.some.some paid vm rel =>
        obtain ⟨_, fresh, rfl⟩ := rel
        have exactSum : (sumLoop v pivot).toUInt64.toNat = absTotal v pivot := by
          simp [sumLoop_exact v pivot bound]
        have finish := writeUint_eq e paid _ (header.toNat % 16) (sumLoop v pivot).toUInt64
          width fresh live₃ rest₃
        rw [exactSum] at finish
        by_cases widths : 1 ≤ width.toNat ∧ width.toNat ≤ 8
        · simpa [guard, bound, widths.1, widths.2, rhs, bind, pure, failure] using finish
        · have hw : ¬(1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ absTotal v pivot < 256^width.toNat) :=
            fun h => widths ⟨h.1, h.2.1⟩
          simpa [guard, bound, widths, hw, rhs, bind, pure, failure] using finish
    · simp [guard, bound, failure]

end RegScript.CSource.BaseValue
