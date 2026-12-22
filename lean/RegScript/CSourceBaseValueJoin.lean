import RegScript.CSource.Value.Join
import RegScript.CSourceBaseValueSegments
import RegScript.CSourceBaseValueBounds

namespace RegScript.CSource.BaseValue
open VM MixedExec CellWrite

def join (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) : Option (State σ) := do
  let (parts, done) ← Segments.call e s ord
  let length := Segments.totalLength e.abi parts
  guard (length ≤ 520)
  let paid ← pay done (Charge.spanUnits e.abi length 8)
  put e paid done.code dst (ValueConcat.output parts (List.replicate 520 0))

theorem join_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (header count : UInt8)
    (sels : Bytes) (family : header.toNat / 16 = 6) (tail : Bytes) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (join e s ord (header.toNat % 16))
      (base e.ctx 0 (ord.map UInt8.toNat) header (count :: sels) (view e s)) := by
  have read := Segments.call_eq e s ord count sels tail good small size wire
  simp only [join, base, family, bind]
  cases lhs : Segments.call e s ord <;> rw [lhs] at read
  all_goals
    cases rhs : VM.segments (view e s) (ord.map UInt8.toNat) count sels <;> rw [rhs] at read
    all_goals cases read
  case none.none.none => exact .none
  case some.some.some phys model rel =>
    obtain ⟨parts,done⟩ := phys
    obtain ⟨vs,vm⟩ := model
    obtain ⟨rfl, suffix, _, fresh, rfl⟩ := rel
    have bounds := Segments.bounds e s ord count sels good rhs
    simp only [Option.bind_some, Segments.totalLength_eq e.abi parts bounds.1 bounds.2, ValueConcat.output_eq]
    by_cases fit : (parts.map List.length).sum ≤ 520
    · simp only [guard, fit, ↓reduceIte, pure, Option.bind_some, Charge.spanUnits_eq _ _ fit]
      have payLaw := pay_eq e done (units (parts.map List.length).sum) fresh small
      cases paid : pay done (units (parts.map List.length).sum) <;> rw [paid] at payLaw
      all_goals
        cases vm : (view e done).debit (units (parts.map List.length).sum) <;> rw [vm] at payLaw
        all_goals cases payLaw
      case none.none.none => exact .none
      case some.some.some next m agrees =>
        obtain ⟨_, valid, rfl⟩ := agrees
        exact put_eq e _ _ _ _ valid fresh.1 suffix
    · simp [guard, fit, failure]

theorem join_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : join e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [join, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, segments, _, _, _, _, written⟩ := done
  exact (put_len written).trans (Segments.call_len segments)

end RegScript.CSource.BaseValue
