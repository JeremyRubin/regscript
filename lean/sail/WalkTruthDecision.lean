import WalkTruthSlot

/-! Both outcomes after scanning the bytes and the false shortcut
  converge on the same saved frame before selecting the arm. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}

theorem TruthCode.store (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (result : Decision text domain s w a start (some yes))
    (fields : Target v w n mid stop) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) :
    ∃ k t, Preserved w t ∧ Link.AtPC text domain s k
      (if yes then start+664 else start+693) t (recordSlot v n len stop a) := by
  obtain ⟨fuel, u, held, step⟩ := result
  have saved := fields.keep held
  rcases step with ⟨rfl, skip⟩ | ⟨test, hit⟩
  · refine ⟨fuel+4, put u 10 len, held.trans (.put_reg _ _ _ rfl), ?_⟩
    apply skip.then_segment image (by decide)
    rw [code.skip]
    exact saved.record stack small fits within limit (fun size =>
      .tail (address (start+693)) (put u 10 size)) (Link.Reaches.tail _ _ _ _)
  let out := fun size => put (put u 11 size) 10 (rv.mask (u 10) 1)
  refine ⟨fuel+6, out len, ?_, ?_⟩
  · unfold out
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact held
  apply hit.then_segment image (by decide)
  rw [code.decision]
  refine saved.record stack small fits within limit (fun size =>
    if rv.mask (u 10) 1 = 0 then .tail (address (start+693)) (out size)
    else .tail (address (start+664)) (out size)) ?_
  have bitZero : rv.mask (u 10) 1 = 0 ↔ yes = false := by
    rw [test]
    cases yes <;> decide
  by_cases no : yes = false
  · rw [if_pos (bitZero.mpr no), no]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (mt bitZero.mp no), show yes = true by cases yes <;> simp_all]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
