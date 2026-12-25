import WalkExecAllProductModel
import WalkExecAllProductEntry
import ExecProductCompute

/-! The kind selects the product fee and operand list. Both formats
  resolve their inputs before writing the high and low words. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def productArgs (kind high l r c d : UInt8) : Bytes :=
  kind :: (highPrefix kind high ++ (l::r::ProductOp.inputs kind c d []))

theorem productArgs.shape (kind high l r c d : UInt8) (rest : Bytes) :
    productArgs kind high l r c d ++ rest =
      kind :: (highPrefix kind high ++ (l::r::ProductOp.inputs kind c d rest)) := by
  unfold productArgs ProductOp.inputs
  split <;> simp [List.append_assoc]

theorem productArgs.decode {kind : UInt8} {ops : Bytes}
    (allowed : ReleaseProduct.handles kind = true)
    (width : (kind::ops).length = ReleaseProduct.width kind) :
    ∃ high l r c d, (kind = 12 ∨ (176 ≤ kind.toNat ∧ kind.toNat ≤ 191 ∧ high = kind)) ∧
      kind::ops = productArgs kind high l r c d := by
  by_cases extra : kind = 12
  · subst kind
    have len : ops.length = 5 := Nat.succ.inj width
    rcases ops with _ | ⟨high, _ | ⟨l, _ | ⟨r, _ | ⟨c, tail⟩⟩⟩⟩ <;> simp at len
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨high, l, r, c, d, .inl rfl, rfl⟩
  simp [ReleaseProduct.handles, extra] at allowed
  simp [ReleaseProduct.width, extra] at width
  rcases ops with _ | ⟨l, tail⟩
  · contradiction
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj width)
  exact ⟨kind, l, r, 0, 0, .inr ⟨allowed.1, allowed.2, rfl⟩,
    by simp [productArgs, highPrefix, ProductOp.inputs, extra]⟩

theorem ProductEffects.run {effects : ReleaseControl.Effects State} (model : ProductEffects effects)
    (ords : List Nat) (pos : Nat) (b kind high l r c d : UInt8) (st : State)
    (family : b.toNat/16 = 11)
    (route : kind = 12 ∨ (176 ≤ kind.toNat ∧ kind.toNat ≤ 191 ∧ high = kind))
    (clean : st.code = []) :
    effects.ordinary ords pos b (productArgs kind high l r c d) st =
      if 16 ≤ ProductOp.destination kind high ∨ st.remaining < ProductOp.fee kind then none
      else (ProductOp.total (number st ords.head?) kind l r c d).bind fun n =>
        productWrite st b high (ProductOp.fee kind) n := by
  rcases route with rfl | ⟨lo, hi, dst⟩
  · simpa only [productArgs, highPrefix, ProductOp.inputs, ProductOp.destination, ProductOp.fee,
      ProductOp.total, ↓reduceIte, List.cons_append, List.nil_append, Option.bind_assoc,
      Option.bind_some] using model.muladd ords pos b high l r c d st family clean
  subst high
  have short : kind ≠ 12 := by rintro rfl; exact absurd lo (by decide)
  have valid := Nat.not_le_of_lt (Nat.mod_lt kind.toNat (show 0 < 16 by decide))
  simpa only [productArgs, highPrefix, ProductOp.inputs, ProductOp.destination, ProductOp.fee,
    ProductOp.total, short, ↓reduceIte, List.nil_append, Option.bind_assoc, Option.bind_some,
    valid, false_or] using model.mul ords pos b kind l r st family ⟨lo, hi⟩ clean

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
