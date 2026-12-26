import WalkEntry

/-! Account for both stack frames and the advancing cursor. The
only memory change visible to the caller outside its stack is the
reader position word. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def atRange (start : Nat) (v : Registers) (p len : Nat) (b : UInt8) (bs : List UInt8) :=
  routed start (readRegs v p len b bs)

def nested (start : Nat) (v : Registers) (p len : Nat) (b : UInt8) (bs : List UInt8) :=
  callee start (atRange start v p len b bs)

variable {domain : Nat → Prop} {v w : Registers} {pc p len d start : Nat}
  {m a : RAM} {b : UInt8} {bs : List UInt8}

def FrameKept (w t : Registers) :=
  ∀ i, i ≠ 1 → volatile i = false → i ≠ 8 → t i = w i

theorem routed_kept (start : Nat) (w : Registers) : FrameKept w (routed start w) := by
  intro i _ quiet scratch
  have ne : i ≠ 7 ∧ i ≠ 10 ∧ i ≠ 13 ∧ i ≠ 15 ∧ i ≠ 28 := by simp [volatile] at quiet; omega
  simp only [routed, target, bucket, tested, put, scratch, ne, ↓reduceIte]

theorem Caller.frame (h : Caller domain v pc p len)
    (kept : FrameKept (readRegs v p len b bs) w) :
    Frame domain v pc w (consumed v len b bs m) := by
  have := h.top
  have := h.reader
  have := h.room
  have sp : w 2 = base v := kept 2 (by decide) rfl (by decide)
  refine ⟨by rw [sp, h.top], h.fits 2, h.link, ?_, ?_, ?_⟩
  · intro i quiet other free
    have ne : i ≠ 8 ∧ i ≠ 18 := by
      simp only [slots, List.map, List.mem_cons, List.not_mem_nil] at free
      grind
    have temp : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 ∧ i ≠ 16 ∧
        i ≠ 17 ∧ i ≠ 28 := by
      simp [volatile] at quiet
      omega
    rw [kept i (by rintro rfl; exact free (by decide)) quiet ne.1]
    simp only [readRegs, splitHeader, opened, put, other, temp, ↓reduceIte]
  · rw [sp]
    exact fun i lo hi => h.stack i (by omega) (by omega)
  · intro x mem
    rw [sp]
    have := spills x mem
    have save := Link.saved_words (m := m) (base := base v) (size := 112) h.fits
      (fun y member => (spills y member).2) (by decide +kernel) x mem
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans save

theorem nested_sp : nested start v p len b bs 2 = base v := rfl

theorem Caller.args (h : Caller domain v pc p len) :
    nested start v p len b bs 10 = v 10 ∧ nested start v p len b bs 11 = v 12 :=
  by
    change rv.plus (rv.plus (v 10) 0) 0 = v 10 ∧ rv.plus (v 12) 0 = v 12
    rw [show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (h.fits 10)]
    exact ⟨Nat.mod_eq_of_lt (h.fits 10), Nat.mod_eq_of_lt (h.fits 12)⟩

private theorem bottom (sp : w 2 = base v) : Batch.base w = v 2-288 :=
  (congrArg (fun x => x-176) sp).trans (Nat.sub_sub (v 2) 112 176)

private theorem below (sp : w 2 = base v) : w 2 ≤ v 2 :=
  Nat.le_trans (Nat.le_of_eq sp) (Nat.sub_le _ _)

def Outside (v : Registers) (a m : RAM) :=
  ∀ i, (i < v 2-288 ∨ v 2 ≤ i) → (i < v 12+16 ∨ v 12+24 ≤ i) → a i = m i

theorem Caller.outside (h : Caller domain v pc p len)
    (sp : w 2 = base v) (reader : w 11 = v 12)
    (changed : Batch.Outside w a (consumed v len b bs m)) :
    Outside v a m := by
  have := h.top
  have := h.room
  intro i stack cursor
  have same := changed i
  rw [bottom sp, reader] at same
  have outside := same (stack.imp_right (fun le => Nat.le_trans (below sp) le)) cursor
  rw [outside, consumed, OperandReader.advance, store_outside _ _ _ _ _ cursor]
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  omega

theorem Caller.input (h : Caller domain v pc p len)
    (r : OperandReader (v 12) p len m (b::bs))
    (sp : w 2 = base v) (reader : w 11 = v 12)
    (sep : d+1548 ≤ Batch.base w ∨ w 2 ≤ d+1544) :
    Batch.Operands domain w d p len (consumed v len b bs m) bs := by
  refine ⟨⟨?_, ?_, sep⟩, ?_, h.program, ?_⟩
  · rw [bottom sp, reader]
    exact h.reader.imp_right (fun le => Nat.le_trans (below sp) le)
  · rw [bottom sp]
    exact h.bytes.imp_right (fun le => Nat.le_trans (below sp) le)
  · rw [reader]; exact h.header
  rw [reader]
  exact (h.keep r).skip (k := 1) (by simp)

/-- Sail supplies the width of each physical register at the nested
entry. Indices outside x1..x31 still have the caller's values. -/
theorem Frame.nested_fits {s : Cpu} {addr : Word} {t : Registers}
    (frame : Frame domain v pc w m) (fits : ∀ i, v i < 2^64)
    (kept : Restores w t) (entry : Ready s t addr) : ∀ i, t i < 2^64 := by
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word, eq, _⟩ := entry.gprs ⟨i-1, by omega⟩
    change word.toNat = t (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  have quiet : volatile i = false := by simp [volatile]; omega
  have free : i ∉ slots.map Prod.fst := by simp [slots]; omega
  rw [kept i (by omega) quiet, frame.fixed i quiet (by omega) free]
  exact fits i

theorem Caller.call {addr count : Nat} (h : Caller domain v pc p len)
    (sp : w 2 = base v) (link : w 1 = address addr)
    (fits : ∀ i, w i < 2^64) (pool : Batch.Bindings domain w d count a) :
    Batch.Call domain w a d addr := by
  have := h.top
  have := h.room
  refine ⟨fits, by omega, link, ?_, pool.pool.fits, pool.pool.mapped, pool.pool.stack, pool.pointer⟩
  rw [bottom sp]
  exact fun i lo hi => h.stack i lo (by omega)

theorem Caller.apart (h : Caller domain v pc p len)
    (sp : w 2 = base v) (reader : w 11 = v 12) :
    w 11+24 ≤ w 2+72 ∨ w 2+112 ≤ w 11+16 := by
  have := h.reader
  have := h.top
  have := h.room
  omega

theorem Caller.jump {i : Fin 14} (h : Caller domain v pc p len) (data : Jump domain start m i)
    (stack : slot i + 4 ≤ v 2-288 ∨ v 2 ≤ slot i)
    (cursor : slot i + 4 ≤ v 12+16 ∨ v 12+24 ≤ slot i) :
    Jump domain start (consumed v len b bs m) i := by
  refine ⟨data.mapped, ?_, data.positive⟩
  have := h.top
  have := h.room
  refine (read_disjoint _ _ _ _ _ _ cursor).trans ((read_same _ _ ?_).trans data.value)
  intro i lo hi
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
