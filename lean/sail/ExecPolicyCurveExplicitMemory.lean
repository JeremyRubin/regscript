import ExecPolicyCurveExplicitTake
import ExecPolicyCurveExplicitPrice

/-! Preserve the complete descriptor through rs_take and the receipt. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc policy take fuel p len table target user : Nat}
  {work : Work} {width : UInt8} {fields rest : Bytes}

def paidFields (v : Registers) (m : RAM) (p len : Nat) (width : UInt8) (fields rest : Bytes)
    (work : Work) :=
  receipt v (fieldRAM v m p len fields rest) (bodyCost work (explicitFee width.toNat))

theorem paidFields.keep (stack : Stack domain v pc) (i : Nat)
    (frame : i < base v ∨ v 2 ≤ i) (reader : i < v 11+16 ∨ v 11+24 ≤ i)
    (meter : i < v 10+16 ∨ v 10+24 ≤ i) :
    paidFields v m p len width fields rest work i = m i :=
  (receipt_outside _ _ _ _ meter).trans (fieldRAM.keep stack i frame reader)

theorem paidFields.reader (stack : Stack domain v pc)
    (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (input : OperandReader (v 11) p len m (fields++rest))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (safe : p+len ≤ v 10 ∨ v 10+352 ≤ p) :
    OperandReader (v 11) p len (paidFields v m p len width fields rest work) rest :=
  (fieldRAM.reader stack input above apart).keep fun i area =>
    receipt_outside _ _ _ _ (by omega)

theorem paidFields.descriptor (stack : Stack domain v pc)
    (input : OperandReader (v 11) p len m (fields++rest))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (safe : p+len ≤ v 10 ∨ v 10+352 ≤ p)
    (bound : (width::(fields++rest)).length ≤ len)
    (data : SourceOp.Borrow domain m (p+(len-(width::(fields++rest)).length)) (width::fields)) :
    SourceOp.Borrow domain (paidFields v m p len width fields rest work)
      (p+(len-(width::(fields++rest)).length)) (width::fields) := by
  have := input.separate
  have size : (width::fields).length ≤ (width::(fields++rest)).length := by simp
  exact data.keep fun i lo hi => keep stack i (by omega) (by omega) (by omega)

theorem fieldRAM.span (stack : Stack domain v pc) (above : v 2 ≤ v 11)
    (input : OperandReader (v 11) p len m (fields++rest))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (nonnull : p ≠ 0)
    (bound : (width::(fields++rest)).length ≤ len)
    (data : SourceOp.Borrow domain m (p+(len-(width::(fields++rest)).length)) (width::fields)) :
    let z := fieldRAM v m p len fields rest
    let start := p+(len-(width::(fields++rest)).length)
    readLE z 8 (base v+16) = start+1 ∧ readLE z 8 (base v+24) = fields.length ∧
      SourceOp.Borrow domain z (start+1) fields := by
  have := stack.top
  have room := data.tail.room
  have enough : fields.length ≤ (fields++rest).length := by simp
  have fits : len-(fields++rest).length+(fields++rest).length < 2^64 := by
    rw [Nat.sub_add_cancel input.remaining]
    exact input.fits
  obtain ⟨ptr, size⟩ := Take.span (rd := v 11) (dst := base v+16) m p fits enough
    (by omega) (.inl (by omega))
  have leading : (width::(fields++rest)).length = (fields++rest).length+1 := rfl
  rw [RVReader.borrowed, if_neg nonnull, Nat.mod_eq_of_lt (by omega)] at ptr
  refine ⟨ptr.trans (by omega), size, ?_⟩
  have := input.separate
  exact data.tail.keep fun i lo hi => keep stack i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve
