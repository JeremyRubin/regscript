import WalkTruthDecision

/-! The true arm keeps the cursor and shortens the limit. The
  false arm sets the cursor to the split and runs up to resume.
  Both paths return success through the same helper epilogue. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}

theorem branchRAM.keep {i : Nat} (small : n < 36)
    (away : i < v 12+8 ∨ v 12+456 ≤ i) :
    branchRAM v n len mid stop yes a i = a i := by
  unfold branchRAM
  split
  · exact save.outside i (by omega) (by omega)
  rw [save.outside i (by omega) (by omega), store_outside _ _ _ _ _ (by omega)]

theorem branchRAM.nested
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) :
    let z := branchRAM v n len mid stop yes a
    Nested layout domain v pc u z w z := by
  have := layout.below h
  have := layout.top h
  have := h.top
  have := live.outer.sp
  have := h.room
  refine ⟨live.outer.keep (Restores.refl _) ?_, fun _ _ _ => rfl,
    live.sp, live.fixed, ?_⟩
  · exact fun i lo hi => branchRAM.keep small (by omega)
  intro x mem
  have := layout.bounds x mem
  exact (read_same _ _ (fun i lo hi => branchRAM.keep small (by omega))).trans
    (live.saved x mem)

def rightRegs (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus 0 (2^64-1))) 10 (op.right (op.plus 0 (2^64-1)) 32)
  put t 8 (op.mask (t 9) (t 10))

theorem TruthCode.moveRight (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+674) w (record v n len stop a))
    (fields : Target v w n mid stop) (stack : Stack domain v) (within : stop < 2^32) :
    rightRegs rv w 8 = stop ∧ Link.AtPC text domain s (fuel+5) (start+609)
      (rightRegs rv w) (storeLE (record v n len stop a) 8 (v 12+16) mid) := by
  constructor
  · have formula (op : Alu) :
        rightRegs op w 8 = op.mask (w 9) (op.right (op.plus 0 (2^64-1)) 32) := rfl
    rw [formula, fields.resume]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow within
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.right, fields.reader, fields.splitPC,
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem TruthCode.limit (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+609) w a) (stack : Stack domain v)
    (rd : w 11 = v 12) (size : w 8 = n) :
    Link.AtPC text domain s (fuel+2) (start+611) (put w 10 1) (storeLE a 8 (v 12+8) n) := by
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.finish, rd, size, show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem TruthCode.arm (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (result : Decision text domain s w a start (some yes))
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (fields : Target v w n mid stop) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) :
    let z := branchRAM v n len mid stop yes a
    ∃ k t, Nested layout domain v pc u z t z ∧ t 10 = 1 ∧
      Link.AtPC text domain s k (start+611) t z := by
  obtain ⟨k, t, kept, done⟩ := code.store image result fields stack small fits within limit
  have data := fields.keep kept
  have held := branchRAM.nested (mid := mid) (stop := stop) (yes := yes)
    (live.resume kept.saved) h apart small
  cases yes with
  | true =>
    change Link.AtPC _ _ _ k (start+609) _ _ at done
    exact ⟨_, _, held.write 10 1 (by decide), rfl,
      code.limit image done stack data.reader data.splitPC⟩
  | false =>
    change Link.AtPC _ _ _ k (start+674) _ _ at done
    obtain ⟨size, next⟩ := code.moveRight image done data stack (by omega)
    have back := code.limit image next stack data.reader size
    rw [← branchRAM.right] at back
    refine ⟨_, _, ?_, rfl, back⟩
    unfold rightRegs
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact held

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
