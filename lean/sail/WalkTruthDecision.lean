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

theorem TruthCode.storeTest (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+652) w a) (result : w 10 = bit yes)
    (fields : Target v w n mid stop) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) :
    ∃ k t, Retains w t ∧ Link.AtPC text domain s k
      (if yes then start+609 else start+674) t (record v n len stop a) := by
  let t := put (put w 13 len) 10 (rv.mask (w 10) 1)
  have kept : Retains w t := by
    unfold t
    exact ((Retains.refl w).put 13 _ (by decide)).put 10 _ (by decide)
  have branch : t 10 ≠ 0 ↔ yes = true := by
    change rv.mask (w 10) 1 ≠ 0 ↔ _
    rw [result]
    cases yes <;> decide
  have := stack.room
  have back : Link.AtPC text domain s (fuel+6) (if yes then start+609 else start+658)
      t (record v n len stop a) := by
    apply hit.then_segment image (by decide)
    rw [code.decision, fields.slot, fields.reader, fields.resume,
      show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (stack.field (by decide)) limit ?_
    rw [show rv.plus (v 12+12*n+24) 0 = v 12+12*n+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12+12*n+24) 4 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12+12*n+24) 8 = v 12+12*n+32 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store (show rv.low len = len from Nat.mod_eq_of_lt fits) ?_
    refine Link.Reaches.store (show rv.low stop = stop from Nat.mod_eq_of_lt (by omega)) ?_
    refine Link.Reaches.store (show rv.low 0 = 0 from rfl) ?_
    by_cases enter : yes = true
    · rw [if_pos (branch.mpr enter), if_pos enter]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt branch.mp enter), if_neg enter]
    exact Link.Reaches.tail _ _ _ _
  cases yes with
  | true => exact ⟨_, t, kept, back⟩
  | false =>
    change Link.AtPC _ _ _ _ (start+658) _ _ at back
    exact ⟨_, t, kept, back.then_tail image (by decide) (code.jump t)⟩

theorem TruthCode.store (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (result : Decision text domain s w a start (some yes))
    (fields : Target v w n mid stop) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) :
    ∃ k t, Retains w t ∧ Link.AtPC text domain s k
      (if yes then start+609 else start+674) t (record v n len stop a) := by
  obtain ⟨_, t, held, step⟩ := result
  rcases step with ⟨rfl, skip⟩ | ⟨test, hit⟩
  · exact ⟨_, _, held.put 10 len (by decide),
      code.skipZero image skip (fields.keep held) stack small fits within limit⟩
  obtain ⟨_, _, kept, done⟩ := code.storeTest image hit test (fields.keep held) stack
    small fits within limit
  exact ⟨_, _, held.trans kept, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
