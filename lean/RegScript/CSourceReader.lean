import RegScript.CSourceReaderCore
import RegScript.CSourcePolicy

namespace RegScript.CSource.Reader

/-- Once scan_policy has selected a fixed-format group, its final
rs_take with a null output advances precisely by the arity or rejects.
The framed operands include the already consumed policy kind. -/
theorem fixed_policy {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (arity : Fin 4) (choice : (scanPolicyFormat kind).toNat = arity.val) :
    Option.Rel (fun next f => next.Live memory sizeMax ∧
      f = Wire.Frame.op (kind :: (r.unread memory).take arity.val) (next.unread memory))
      (take? arity.val r) (Wire.CPolicyFrame.framed (scanPolicyFormat kind).toNat kind (r.unread memory)) := by
  rw [choice]
  have form : Wire.CPolicyFrame.framed arity.val kind (r.unread memory) =
      Wire.fixed (1 + arity.val) (kind :: r.unread memory) := by
    have bound := arity.isLt
    have small : arity.val = 0 ∨ arity.val = 1 ∨ arity.val = 2 ∨ arity.val = 3 := by omega
    rcases small with e | e | e | e <;> rw [e] <;> rfl
  rw [form, Wire.CPolicyFrame.fixed_prefix]
  have len := unread_length h
  by_cases enough : arity.val ≤ r.len - r.pos
  · have fits : 1 + arity.val ≤ (kind :: r.unread memory).length := by simp [len]; omega
    simp only [take?, take_eq, enough, fits, if_true]
    apply Option.Rel.some
    refine ⟨skip_live h enough, ?_⟩
    rw [unread_skip]
    simp [Nat.add_comm 1]
  · have short : ¬1 + arity.val ≤ (kind :: r.unread memory).length := by simp [len]; omega
    rw [if_neg short]
    simp [take?, take_eq, enough]

end RegScript.CSource.Reader
