import ExecReductionWriteCode

/-! A decreasing index tracks the right-to-left byte stores.
  Each shift corresponds to the next byte of VM.bigEndian. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace ReductionWrite

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel n width k : Nat}

private theorem digitStep (code : ReductionWrite (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+816) w m)
    (cur : Cursor domain v w pc m width)
    (dst : w 10 = base v+1568+k) (small : k < 8) (word : w 12 < 2^64) :
    let a := storeLE m 1 (base v+1568+k) (w 12%256)
    ∃ u, Cursor domain v u pc a width ∧ u 12 = w 12 >>> 8 ∧ u 14 = w 12 ∧
      (k ≠ 0 → u 10 = base v+1568+(k-1)) ∧ Link.AtPC text domain s (fuel+5)
        (if k = 0 then start+821 else start+816) u a := by
  have := cur.stack.fits 2
  have := cur.stack.top
  have eq (op : Alu) : next op w 10 = op.plus (w 10) (2^64-1) ∧
      next op w 14 = op.plus (w 12) 0 := ⟨rfl, rfl⟩
  have regs : Preserved w (next rv w) := by
    unfold next
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have advance : k ≠ 0 → next rv w 10 = base v+1568+(k-1) := by
    rw [(eq rv).1, dst]
    simp only [rv, add]
    omega
  have stop : next rv w 10 = w 11 ↔ k = 0 := by
    rw [(eq rv).1, dst, cur.stop]
    simp only [rv, add]
    omega
  refine ⟨next rv w, ⟨⟨cur.toFrame.keep regs (fun i lo hi => store_outside _ _ _ _ _ (by omega)),
    cur.machine, cur.dest, cur.reader⟩, cur.size, cur.stop⟩, rfl,
    (eq rv).2.trans (Nat.mod_eq_of_lt word), advance, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.digit, dst, show rv.plus (base v+1568+k) 0 = base v+1568+k from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  by_cases last : k = 0
  · rw [if_neg (fun ne => ne (stop.mpr last)), if_pos last]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (mt stop.mp last), if_neg last]
  exact Link.Reaches.tail _ _ _ _

private theorem digits (code : ReductionWrite (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+816) w m)
    (cur : Cursor domain v w pc m width)
    (dst : w 10 = base v+1568+k) (small : k < width) (bound : width ≤ 8)
    (value : w 12 = n >>> (8*(width-1-k))) (valid : n < 2^64) :
    ∃ f u a, Cursor domain v u pc a width ∧ u 14 = n >>> (8*(width-1)) ∧
      (∀ i, i < base v+1568 ∨ base v+1568+k < i → a i = m i) ∧
      (∀ j, j ≤ k → readLE a 1 (base v+1568+j) = (n >>> (8*(width-1-j)))%256) ∧
      Link.AtPC text domain s f (start+821) u a := by
  induction k generalizing fuel w m with
  | zero =>
    have word : w 12 < 2^64 := by rw [value]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) valid
    obtain ⟨u, live, _, high, _, step⟩ := digitStep code image hit cur dst (by omega) word
    refine ⟨_, u, _, live, high.trans value, fun i away => store_outside _ _ _ _ _ (by omega),
      ?_, step⟩
    intro j le
    have eq : j = 0 := by omega
    subst j
    rw [← value]
    exact read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256))
  | succ k ih =>
    have word : w 12 < 2^64 := by rw [value]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) valid
    obtain ⟨u, live, rest, _, advance, step⟩ := digitStep code image hit cur dst (by omega) word
    rw [if_neg (by omega)] at step
    have shifted : u 12 = n >>> (8*(width-1-k)) := by
      rw [rest, value, ← Nat.shiftRight_add, show 8*(width-1-(k+1))+8 = 8*(width-1-k) by omega]
    obtain ⟨_, t, a, held, high, same, bytes, done⟩ :=
      ih step live (advance (by omega)) (by omega) shifted
    refine ⟨_, t, a, held, high, fun i away =>
      (same i (by omega)).trans (store_outside _ _ _ _ _ (by omega)), ?_, done⟩
    intro j le
    by_cases last : j = k+1
    · subst j
      rw [← value]
      exact (read_same _ _ (fun i lo hi => same i (by omega))).trans
        (read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256)))
    exact bytes j (by omega)

theorem loop (code : ReductionWrite (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+816) w m)
    (cur : Cursor domain v w pc m width)
    (value : w 12 = n) (dst : w 10 = base v+1568+(width-1))
    (mapped : Mapped domain 1648 (base v)) (positive : 1 ≤ width) (bound : width ≤ 8)
    (valid : n < 2^64) :
    ∃ f u a, Cursor domain v u pc a width ∧ u 14 = n >>> (8*(width-1)) ∧
      (∀ i, i < base v+1568 ∨ base v+1576 ≤ i → a i = m i) ∧
      SourceOp.Borrow domain a (base v+1568) (VM.bigEndian n width) ∧
      Link.AtPC text domain s f (start+821) u a := by
  have := cur.stack.top
  have := cur.stack.fits 2
  obtain ⟨_, t, a, held, high, same, bytes, done⟩ :=
    digits code image hit cur dst (by omega) bound (by simpa using value) valid
  have size : (VM.bigEndian n width).length = width := by simp [VM.bigEndian]
  refine ⟨_, t, a, held, high, fun i away => same i (by omega), ⟨by omega,
    fun i lo hi => mapped i (by omega) (by omega), ?_⟩, done⟩
  intro j b found
  have before := (List.getElem?_eq_some_iff.mp found).choose
  rw [size] at before
  rw [VM.bigEndian, List.getElem?_map, List.getElem?_eq_getElem (by simp; exact before),
    List.getElem_reverse, List.getElem_range] at found
  cases found
  rw [List.length_range]
  exact bytes j (by omega)

end ReductionWrite

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
