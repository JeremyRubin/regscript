import WalkRewind
import RegScript.CWalkResume

/-! Relate live WalkState fields to the native physical walker.
Lists are innermost first. Arrays grow in the opposite direction.
Inactive entries carry no condition. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Execute

structure Slot (v : Registers) (n : Nat) (a : RAM) (f : Native.Execute.Saved) : Prop where
  range : Range v n f.parentEnd f.resume a
  outer : readLE a 1 (v 12+12*n+32) = f.outerOrdinal
  width : readLE a 1 (v 12+12*n+33) = f.repeatLen
  count : readLE a 2 (v 12+12*n+34) = f.visitsLeft

def Frames (v : Registers) (a : RAM) : List Native.Execute.Saved → Prop
  | [] => True
  | f :: fs => Slot v fs.length a f ∧ Frames v a fs

def Ids (v : Registers) (a : RAM) : List Nat → Prop
  | [] => True
  | i :: ids => readLE a 1 (v 12 + ids.length+456) = i ∧ Ids v a ids

structure Resident (v : Registers) (a : RAM) (state : Native.Execute.State) : Prop where
  cursor : readLE a 8 (v 12+16) = state.pc
  limit : readLE a 8 (v 12+8) = state.limit
  depth : readLE a 4 (v 12+460) = state.frames.length
  loops : readLE a 4 (v 12+464) = state.ordinals.length
  frames : Frames v a state.frames
  ids : Ids v a state.ordinals

variable {domain : Nat → Prop} {v : Registers} {pc p len n j left parent pos : Nat}
  {m a : RAM} {fs : List Native.Execute.Saved} {ids : List Nat} {f : Native.Execute.Saved}

theorem Frames.keep (fields : Frames v m fs)
    (same : ∀ i, v 12+24 ≤ i → i < v 12+24+12*fs.length → a i = m i) :
    Frames v a fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    obtain ⟨slot, lower⟩ := fields
    rw [List.length_cons, Nat.mul_succ] at same
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ih lower (fun i lo hi => same i lo (by omega))⟩
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans slot.range.size
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans slot.range.resume
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans slot.outer
    · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans slot.width
    exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans slot.count

theorem Ids.keep (fields : Ids v m ids)
    (same : ∀ i, v 12+456 ≤ i → i < v 12+456 + ids.length → a i = m i) :
    Ids v a ids := by
  induction ids with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨slot, lower⟩ := fields
    rw [List.length_cons] at same
    refine ⟨?_, ih lower (fun i lo hi => same i lo (by omega))⟩
    exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans slot

theorem Stack.initial (stack : Stack domain v) (h : Caller domain v pc p len)
    (i : Nat) (lo : v 12 ≤ i) (hi : i < v 12+472) : saved v m i = m i := by
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  have := h.top
  have := stack.apart
  omega

theorem restore_fields (parentFits : parent < 2^32)
    (posFits : pos < 2^32) (small : fs.length < 36) (count : ids.length ≤ 4)
    (fields : Frames v a fs) (slots : Ids v a ids) (loops : readLE a 4 (v 12+464) = ids.length) :
    Resident v (restoreRange v fs.length parent pos a) ⟨pos, parent, fs, ids⟩ := by
  unfold restoreRange
  refine ⟨read_store _ _ _ _ (show pos < 2^64 by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show parent < 2^64 by omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show fs.length < 2^32 by omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega)]
    exact loops
  · apply fields.keep
    intro i lo hi
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
  apply slots.keep
  intro i lo hi
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

theorem Resident.popIf (stack : Stack domain v) (h : Caller domain v pc p len)
    (state : Resident v m ⟨len, len, f::fs, ids⟩) (small : fs.length < 36)
    (count : ids.length ≤ 4) :
    Resident v (restoreRange v fs.length f.parentEnd f.resume (saved v m))
      ⟨f.resume, f.parentEnd, fs, ids⟩ := by
  obtain ⟨slot, lower⟩ := state.frames
  refine restore_fields (slot.range.size ▸ read_fits m 4 _) (slot.range.resume ▸ read_fits m 4 _)
    small count (lower.keep ?_) ((show Ids v m ids from state.ids).keep ?_) ?_
  · exact fun i lo hi => stack.initial h i (by omega) (by omega)
  · exact fun i lo hi => stack.initial h i (by omega) (by omega)
  exact (stack.read h (by decide)).trans state.loops

theorem Resident.popRepeat (stack : Stack domain v) (h : Caller domain v pc p len)
    (machine : Ordinals v) {ord : Nat} (state : Resident v m ⟨len, len, f::fs, ord::ids⟩)
    (small : fs.length < 36) (count : ids.length < 4) :
    Resident v (restoreRange v fs.length f.parentEnd f.resume
      (outerState v ids.length f.outerOrdinal (unloop v fs.length ids.length m)))
      ⟨f.resume, f.parentEnd, fs, ids⟩ := by
  obtain ⟨slot, lower⟩ := state.frames
  obtain ⟨_, prev⟩ := state.ids
  have := machine.state
  refine restore_fields (slot.range.size ▸ read_fits m 4 _) (slot.range.resume ▸ read_fits m 4 _)
    small (by omega) (lower.keep ?_) (prev.keep ?_) ?_
  · intro i lo hi
    dsimp only [outerState, unloop, counted]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact stack.initial h i (by omega) (by omega)
  · intro i lo hi
    dsimp only [outerState, unloop, counted]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact stack.initial h i (by omega) (by omega)
  dsimp only [outerState, unloop]
  rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (show ids.length < 2^32 by omega)

theorem Resident.revisit (stack : Stack domain v) (h : Caller domain v pc p len)
    (machine : Ordinals v) {ord : UInt8} (state : Resident v m ⟨len, len, f::fs, ord.toNat::ids⟩)
    (small : fs.length < 36) (count : ids.length < 4) (fits : left < 65536) :
    Resident v (afterAgain v fs.length left ids.length f.resume f.repeatLen ord m)
      ⟨f.resume-f.repeatLen, len, {f with visitsLeft := left}::fs, (ord+1).toNat::ids⟩ := by
  obtain ⟨slot, lower⟩ := state.frames
  obtain ⟨_, prev⟩ := state.ids
  have := machine.state
  let out := afterAgain v fs.length left ids.length f.resume f.repeatLen ord m
  have same (i : Nat) (lo : v 12 ≤ i) (hi : i < v 12+472)
      (cur : i < v 12+16 ∨ v 12+24 ≤ i)
      (visits : i < v 12+12*fs.length+34 ∨ v 12+12*fs.length+36 ≤ i)
      (active : i ≠ v 12 + ids.length+456) : out i = m i := by
    dsimp only [out, afterAgain, advanced, counted]
    rw [store_outside _ _ _ _ _ cur, store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact stack.initial h i lo hi
  have resumeFits : f.resume < 2^32 := slot.range.resume ▸ read_fits m 4 _
  have visits : readLE out 2 (v 12+12*fs.length+34) = left := by
    dsimp only [out, afterAgain, advanced, counted]
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  have active : readLE out 1 (v 12 + ids.length+456) = (ord+1).toNat := by
    dsimp only [out, afterAgain, advanced]
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (ord+1).toNat_lt
  refine ⟨read_store _ _ _ _ (show f.resume-f.repeatLen < 2^64 by omega),
    (read_same _ _ ?_).trans state.limit, (read_same _ _ ?_).trans state.depth,
    (read_same _ _ ?_).trans state.loops,
    ⟨⟨⟨(read_same _ _ ?_).trans slot.range.size, (read_same _ _ ?_).trans slot.range.resume⟩,
      (read_same _ _ ?_).trans slot.outer, (read_same _ _ ?_).trans slot.width, visits⟩,
      lower.keep ?_⟩, ⟨active, prev.keep ?_⟩⟩
  all_goals
    intro i lo hi
    exact same i (by omega) (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
