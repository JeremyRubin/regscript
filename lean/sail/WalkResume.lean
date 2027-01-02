import WalkStack

/-! Join the paths that resume a saved range. The final status
instruction and epilogue are common to every WALK_MORE return. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Resume (code : List Insn) (start : Nat) : Prop where
  mode : ∀ w, runSegment code rv 1 (start+102) w =
    if w 11 = 0 then .tail (address (start+164)) w else .tail (address (start+103)) w
  split : ∀ op w, runSegment code op 2 (start+103) w =
    .read 4 (op.plus (w 13) 28) fun pos =>
      let t := put w 10 pos
      if w 17 ≥ pos then .tail (address (start+164)) t else .tail (address (start+105)) t
  adjacent : ∀ op w, runSegment code op 2 (start+105) w =
    .write 8 (op.plus (w 12) 8) (w 10) (.tail (address (start+169)) w)
  parent : ∀ op w, runSegment code op 5 (start+164) w =
    .read 4 (op.plus (w 13) 24) fun len =>
      .read 4 (op.plus (w 13) 28) fun pos =>
      .write 4 (op.plus (w 12) 460) (op.low (w 14)) <|
      .write 8 (op.plus (w 12) 8) len <|
      .write 8 (op.plus (w 12) 16) pos <|
      .tail (address (start+169)) (put (put w 10 len) 11 pos)
  more : ∀ op w, runSegment code op 1 (start+169) w =
    .tail (address (start+170)) (put w 10 (op.plus 0 3))

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n pos parent fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat}

def SameSpills (v : Registers) (a m : RAM) :=
  ∀ i, base v+56 ≤ i → i < base v+112 → a i = saved v m i

theorem SameSpills.write {k offset value : Nat} (same : SameSpills v a m)
    (stack : Stack domain v) (h : Caller domain v pc p len) (room : offset+k ≤ 472) :
    SameSpills v (storeLE a k (v 12+offset) value) m := by
  intro i lo hi
  have := stack.apart
  have := h.top
  refine (store_outside _ _ _ _ _ ?_).trans (same i lo hi)
  omega

theorem Resume.finish (code : Resume (loadLinked text 0) start) (image : Link.Image text)
    (pop : Link.Epilogue (loadLinked text 0) (start+170) 112 slots)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+169) w a)
    (keep : Restores (opened v len len) w) (same : SameSpills v a m) :
    ∃ t, Preserved v t ∧ t 10 = 3 ∧ Link.AtPC text domain s (fuel+10) pc t a := by
  have ret := hit.then_tail image (by decide) (code.more rv w)
  have sp : w 2 = base v := keep 2 (by decide) rfl
  refine pop.run image ret (by change w 2 + 112 = v 2; rw [sp, h.top])
    (h.fits 2) h.link (by decide) (by decide) (by decide) ?_ ?_
  · intro i quiet other free
    have ne : i ≠ 18 ∧ i ≠ 1 := by simp [slots] at free; omega
    have temp : i ≠ 10 ∧ i ≠ 7 ∧ i ≠ 17 := by simp [volatile] at quiet; omega
    rw [put, if_neg temp.1, keep i ne.2 quiet]
    simp only [opened, put, other, temp, ↓reduceIte]
  intro x mem
  have bounds := spills x mem
  have := h.top
  have := h.room
  change x.2+8 ≤ 112 ∧ Mapped domain 8 (w 2+x.2) ∧ readLE a 8 (w 2+x.2) = v x.1
  rw [sp]
  refine ⟨bounds.2, fun i lo hi => h.stack i (by omega) (by omega), ?_⟩
  have original := Link.saved_words (size := 112) (base := base v) (m := m) h.fits
    (fun y member => (spills y member).2) (by decide +kernel) x mem
  exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans original

structure Range (v : Registers) (n parent pos : Nat) (a : RAM) : Prop where
  size : readLE a 4 (v 12+12*n+24) = parent
  resume : readLE a 4 (v 12+12*n+28) = pos

theorem Range.saved (fields : Range v n parent pos m) (stack : Stack domain v)
    (h : Caller domain v pc p len) (small : n < 36) :
    Range v n parent pos (WalkBatch.saved v m) := by
  obtain ⟨size, resume⟩ := fields
  constructor
  · rw [Nat.add_assoc] at size ⊢
    exact (stack.read h (by omega)).trans size
  rw [Nat.add_assoc] at resume ⊢
  exact (stack.read h (by omega)).trans resume

def restoreRange (v : Registers) (n parent pos : Nat) (a : RAM) :=
  let out := storeLE a 4 (v 12+460) n
  storeLE (storeLE out 8 (v 12+8) parent) 8 (v 12+16) pos

theorem Resume.restore (code : Resume (loadLinked text 0) start) (image : Link.Image text)
    (pop : Link.Epilogue (loadLinked text 0) (start+170) 112 slots)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+164) w a)
    (keep : Restores (opened v len len) w) (same : SameSpills v a m)
    (stack : Stack domain v) (small : n < 36) (fields : Range v n parent pos a)
    (ptr : w 12 = v 12) (addr : w 13 = v 12+12*n) (index : w 14 = n) :
    ∃ t, Preserved v t ∧ t 10 = 3 ∧
      Link.AtPC text domain s (fuel+15) pc t (restoreRange v n parent pos a) := by
  have := stack.room
  let u := put (put w 10 parent) 11 pos
  have done : Link.AtPC text domain s (fuel+5) (start+169) u (restoreRange v n parent pos a) := by
    apply hit.then_segment image (by decide)
    rw [code.parent, ptr, addr, index,
      show rv.plus (v 12+12*n) 24 = v 12+12*n+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12+12*n) 28 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega),
      show rv.low n = n from Nat.mod_eq_of_lt (show n < 2^32 by omega)]
    refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) fields.size ?_
    refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) fields.resume ?_
    exact Link.Reaches.store rfl (Link.Reaches.store rfl
      (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)))
  apply code.finish image pop h done (m := m)
  · intro i other quiet
    have temp : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [u, put, temp, ↓reduceIte, keep i other quiet]
  exact ((same.write stack h (by decide)).write stack h (by decide)).write stack h (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
