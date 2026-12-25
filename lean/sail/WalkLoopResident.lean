import WalkLoopNative

/-! Recover the execution stack and the initial zero ordinal after REPEAT. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Execute

structure ExecStack (v : Registers) (m : RAM) (fs : List Saved) (ids : List Nat) : Prop where
  depth : readLE m 4 (v 12+460) = fs.length
  count : readLE m 4 (v 12+464) = ids.length
  frames : Frames v m fs
  slots : Ids v m ids
  outer : readLE m 1 (v 10+72) = ids.headD 0

variable {domain : Nat → Prop} {v : Registers} {pc p len n j : Nat} {fs : List Saved}
  {ids : List Nat} {m a : RAM} {x : Prefix} {ord : UInt8}

theorem ExecStack.keep (fields : ExecStack v m fs ids) (small : fs.length ≤ 36)
    (limited : ids.length ≤ 4)
    (same : ∀ i, (v 12+24 ≤ i ∧ i < v 12+472) ∨ i = v 10+72 → a i = m i) :
    ExecStack v a fs ids := by
  refine ⟨(read_same _ _ ?_).trans fields.depth, (read_same _ _ ?_).trans fields.count,
    fields.frames.keep ?_, fields.slots.keep ?_, (read_same _ _ ?_).trans fields.outer⟩
  all_goals exact fun i lo hi => same i (by omega)

theorem loopPushRAM.ordinals (machine : Ordinals v) (small : n < 36) (limited : ids.length < 4)
    (exec : v 11 = 0) (slots : Ids v m ids) :
    Ids v (loopPushRAM v len n ids.length x ord m) (0::ids) := by
  have := machine.state
  constructor
  · rw [loopPushRAM, activateLoop, if_neg (fun ne => ne exec), narrow,
      read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega), startOrdinal, read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  apply slots.keep
  intro i lo hi
  rw [loopPushRAM, narrow.outside i (by omega) (by omega), activateLoop.outside i (by omega) (by omega),
    saveLoop.outside i (by omega)]

theorem loopPushRAM.ordinal (machine : Ordinals v) (exec : v 11 = 0) :
    let a := loopPushRAM v len n j x ord m
    readLE a 1 (v 10+72) = 0 ∧ readLE a 1 (v 10+73) = 1 := by
  have := machine.state
  dsimp only [loopPushRAM, narrow]
  rw [activateLoop, if_neg (fun ne => ne exec)]
  constructor
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega), startOrdinal]
    simp [readLE, storeLE]
  rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
    read_disjoint _ _ _ _ _ _ (by omega), startOrdinal]
  simp [readLE, storeLE, show v 10+72+1 = v 10+73 by omega]

theorem ExecStack.enter (fields : ExecStack v m fs ids) (exec : v 11 = 0)
    (machine : Ordinals v) (small : fs.length < 36) (limited : ids.length < 4)
    (fits : len < 2^32) (stop : x.stop len ≤ len)
    (cursor : readLE m 8 (v 12+16) = len-x.rest.length)
    (outer : readLE m 1 (v 10+72) = ord.toNat) :
    Resident v (loopPushRAM v len fs.length ids.length x ord m) (x.enter len fs ids) := by
  have bounds := loopPushRAM.bounds (ord := ord) machine small limited fits stop cursor
  have slot := loopPushRAM.slot (m := m) (ord := ord) machine small limited fits stop
  have eq : x.saved v len ord =
      ⟨len, x.stop len, ids.headD 0, x.width.toNat, x.last.toNat+1⟩ := by
    rw [Prefix.saved, Prefix.visits, if_neg (fun ne => ne exec), outer.symm.trans fields.outer]
  rw [eq] at slot
  exact ⟨bounds.cursor, bounds.limit, bounds.depth, bounds.loops,
    ⟨slot, fields.frames.keep (loopPushRAM.lower machine small limited)⟩,
    loopPushRAM.ordinals machine small limited exec fields.slots⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
