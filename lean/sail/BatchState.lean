import BatchGuard

/-! Preserve the state that later argument and return paths actually
use. The continuation flag, argument index and descriptor can change.
The ID test sets s2 to COMPLETE. All later successful execution paths
rely on this register still holding that value. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId

noncomputable section

variable {domain : Nat → Prop} {v w u : Registers} {d pc : Nat} {m a : RAM}
  {text : List Nat} {s : Cpu} {l : Site} {fuel : Nat}

def Fixed (w u : Registers) : Prop :=
  ∀ i, volatile i = false → i ∉ [1,20,22,26] → u i = w i

theorem Fixed.refl (w : Registers) : Fixed w w := fun _ _ _ => rfl

theorem Fixed.trans {z : Registers} (h : Fixed w u) (k : Fixed u z) : Fixed w z :=
  fun i quiet held => (k i quiet held).trans (h i quiet held)

theorem Fixed.put (h : Fixed w u) (i x : Nat) (ok : volatile i = true ∨ i ∈ [1,20,22,26]) :
    Fixed w (RV64.put u i x) := by
  intro j quiet held
  have ne : j ≠ i := by rintro rfl; simp [quiet, held] at ok
  exact (if_neg ne).trans (h j quiet held)

theorem Stable.fixed (h : Stable w u) (status : u 18 = w 18) : Fixed w u := by
  intro i quiet held
  by_cases s : i = 18
  · subst i; exact status
  exact h i quiet (by rintro rfl; exact held (by decide)) s

theorem Stable.status (w : Registers) (x y : Nat) : Stable w (put (put w 18 x) 10 y) := by
  intro i quiet _ other
  have ne : i ≠ 10 := by simp [volatile] at quiet; omega
  simp only [put, ne, other, ↓reduceIte]

theorem Saved.status (h : Saved domain w v m pc) : Saved domain (put w 18 1) v m pc := by
  refine ⟨h.top, h.room, h.link, ?_, h.mapped, h.saved⟩
  intro i quiet other away
  have ne : i ≠ 18 := by rintro rfl; exact away (by decide)
  rw [put, if_neg ne]
  exact h.fixed i quiet other away

theorem Saved.move (h : Saved domain w v m pc) (keep : Fixed w u) :
    Saved domain u v m pc := by
  have sp : u 2 = w 2 := keep 2 rfl (by decide)
  refine ⟨by rw [sp, h.top], h.room, h.link, ?_, by rw [sp]; exact h.mapped, ?_⟩
  · intro i quiet other away
    have held : i ∉ [1,20,22,26] := by
      simp only [slots, List.map, List.mem_cons, List.not_mem_nil] at away ⊢
      grind
    exact (keep i quiet held).trans (h.fixed i quiet other away)
  · rw [sp]; exact h.saved

def ScanFlags (w : Registers) : Prop := w 27 = 0 ∧ w 25 ≠ 0 ∧ w 21 = 0

structure ExecFlags (v w : Registers) : Prop where
  charge : w 27 = 0 ↔ v 12 ≠ 0x5d
  restore : w 25 = 0 ↔ v 12 = 0x5e
  age : w 21 = base v+32

structure Active (domain : Nat → Prop) (v : Registers) (pc d : Nat)
    (w : Registers) (m : RAM) : Prop where
  frame : Saved domain w v m pc
  sp : w 2 = base v
  reader : w 8 = v 11
  machine : w 9 = v 10
  scan : w 19 = v 13
  batch : w 23 = if v 12 = 0x5d then 1 else 0
  pool : w 24 = d
  scanning : v 13 = 1 → ScanFlags w
  executing : v 13 = 0 → ExecFlags v w
  mask : readLE m 8 (base v+8) = 32767
  success : w 18 = 1
  single : readLE m 8 (base v+16) = if v 12 = 0x5d then 0 else 1

theorem Active.move (h : Active domain v pc d w m) (keep : Fixed w u) :
    Active domain v pc d u m := by
  refine ⟨h.frame.move keep, (keep 2 rfl (by decide)).trans h.sp,
    (keep 8 rfl (by decide)).trans h.reader, (keep 9 rfl (by decide)).trans h.machine,
    (keep 19 rfl (by decide)).trans h.scan, (keep 23 rfl (by decide)).trans h.batch,
    (keep 24 rfl (by decide)).trans h.pool, ?_, ?_, h.mask, (keep 18 rfl (by decide)).trans h.success, h.single⟩
  · intro mode
    unfold ScanFlags
    rw [keep 27 rfl (by decide), keep 25 rfl (by decide), keep 21 rfl (by decide)]
    exact h.scanning mode
  · intro mode
    have f := h.executing mode
    exact ⟨by rw [keep 27 rfl (by decide), f.charge], by rw [keep 25 rfl (by decide), f.restore],
      (keep 21 rfl (by decide)).trans f.age⟩

theorem Active.store (h : Active domain v pc d w m)
    (same : ∀ i, (base v+8 ≤ i ∧ i < base v+24) ∨
      (base v+72 ≤ i ∧ i < base v+176) → a i = m i) :
    Active domain v pc d w a := by
  refine { h with frame := h.frame.store ?_, mask := ?_, single := ?_ }
  · rw [h.sp]
    exact fun i lo hi => same i (.inr ⟨lo, hi⟩)
  · exact (read_same 8 (base v+8) fun i lo hi => same i (.inl ⟨lo, by omega⟩)).trans h.mask
  · exact (read_same 8 (base v+16) fun i lo hi => same i (.inl ⟨by omega, hi⟩)).trans h.single

/-- Any rejection edge can use the same epilogue, including one
taken after the cursor or budget changed. -/
theorem Active.reject (h : Active domain v pc d w m) (image : Link.Image text)
    (layout : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel l.reject w m) :
    ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s (fuel+17) pc t m := by
  have start := hit.then_tail image (by decide) (layout.fail w)
  exact finish image pop h.frame (Stable.status w 0 0) start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
