import Zstd.Paged.EntryState

/-! The two memset calls have different lengths. Each clears every
    unassigned byte of Output and leaves the entire save area intact. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def fillLength : Mode → Nat | .visit => 176 | .plan => 168

def setFields (mode : Mode) (v : Registers) (p : Nat) (a : RAM) : RAM :=
  let b := storeLE (storeLE a 8 p (v 13)) 4 (p+12) (v 14)
  match mode with
  | .visit => storeLE (storeLE b 8 (p+160) (v 15)) 8 (p+168) (v 16)
  | .plan => storeLE b 8 (p+176) (v 15)

def Mode.cleared (mode : Mode) (v : Registers) (m : RAM) :=
  Link.fillBytes (mode.saved v m) (mode.output v+8) 0 (fillLength mode)

def Mode.written (mode : Mode) (v : Registers) (m : RAM) :=
  setFields mode v (mode.output v) (mode.cleared v m)

variable {mode : Mode} {v w : Registers} {a m : RAM} {p : Nat} {domain : Nat → Prop}

private theorem writtenFields (fits : ∀ i, v i < 2^64) (cap : Capacity (v 14))
    (blank : ∀ i, p+8 ≤ i → i < p+8+fillLength mode → a i = 0) :
    Descriptor mode v p (setFields mode v p a) := by
  let b := storeLE (storeLE a 8 p (v 13)) 4 (p+12) (v 14)
  let z := setFields mode v p a
  have low : ∀ i, i < p+160 → z i = b i := by
    intro i hi
    cases mode <;> dsimp only [z, setFields]
    · rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    rw [store_outside _ _ _ _ _ (by omega)]
  have clean : ∀ i, p+8 ≤ i → (i < p+12 ∨ p+16 ≤ i) → i < p+160 → z i = 0 := by
    intro i lo away hi
    have len : 168 ≤ fillLength mode := by cases mode <;> decide
    rw [low i hi, show b i = a i by
      unfold b
      rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]]
    exact blank _ lo (by omega)
  refine ⟨?_, ?_, ?_, fun i lo hi => clean i (by omega) (.inr lo) hi, ?_, ?_, ?_⟩
  · refine Eq.trans (read_same _ _ ?_) (read_store a 8 p _ (fits 13))
    intro i lo hi
    refine Eq.trans (low i (by omega)) ?_
    exact store_outside _ _ _ _ _ (by omega)
  · refine Eq.trans (read_same (other := fun _ => 0) _ _ ?_) rfl
    exact fun i lo hi => clean i lo (.inl hi) (by omega)
  · have := cap.2
    refine Eq.trans (read_same _ _ ?_) (read_store (storeLE a 8 p (v 13)) 4 (p+12) (v 14)
      (by omega))
    exact fun i lo hi => low i (by omega)
  · cases mode
    · refine Eq.trans (read_same _ _ ?_) (read_store b 8 (p+160) (v 15) (fits 15))
      exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
    refine Eq.trans (read_same (other := fun _ => 0) _ _ ?_) rfl
    intro i lo hi
    change storeLE b 8 (p+176) (v 15) i = 0
    unfold b
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
    exact blank i (by omega) (by change i < p+8+168; omega)
  · cases mode
    · exact read_store _ _ _ _ (fits 16)
    refine Eq.trans (read_same (other := fun _ => 0) _ _ ?_) rfl
    intro i lo hi
    change storeLE b 8 (p+176) (v 15) i = 0
    unfold b
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
    exact blank i (by omega) (by change i < p+8+168; omega)
  cases mode
  · refine Eq.trans (read_same (other := fun _ => 0) _ _ ?_) rfl
    intro i lo hi
    change storeLE (storeLE b 8 (p+160) (v 15)) 8 (p+168) (v 16) i = 0
    unfold b
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact blank i (by omega) (by change i < p+8+176; omega)
  exact read_store _ _ _ _ (fits 15)

private theorem writtenOutside {i : Nat} (away : i < mode.output v ∨ mode.output v+184 ≤ i) :
    mode.written v m i = mode.saved v m i := by
  have len : fillLength mode ≤ 176 := by cases mode <;> decide
  have clean : mode.cleared v m i = mode.saved v m i := by
    rw [Mode.cleared, Link.fillBytes, if_neg (by omega)]
  cases mode <;> dsimp only [Mode.written, setFields]
  · rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact clean
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]
  exact clean

theorem Call.ofInit (h : Entry domain mode v) (allowed : mode.Admit v) (args : Arguments mode v w)
    (table : mode = .plan → Table domain v)
    (indices : mode = .plan → ∀ i, i < pages (v 14) → readLE a 2 (v 15+2 * i) = i)
    (away : ∀ i, (mode = .plan → i < v 15 ∨ v 15+2*pages (v 14) ≤ i) →
      a i = mode.written v m i) : Call domain mode v m w a := by
  obtain ⟨mapped,bound⟩ := h.record
  have untouched : ∀ i, i < v 2 → a i = mode.written v m i := by
    intro i lt
    exact away i (fun plan => .inl (Nat.lt_of_lt_of_le lt (table plan).above))
  have data : Descriptor mode v (mode.output v) (mode.written v m) := by
    apply writtenFields h.fits allowed.1
    intro i lo hi
    rw [Mode.cleared, Link.fillBytes, if_pos ⟨lo,hi⟩]
    rfl
  have read (n p : Nat) (endByte : p+n ≤ v 2) :
      readLE a n p = readLE (mode.written v m) n p :=
    read_same _ _ (fun i _ hi => untouched i (by omega))
  refine ⟨args, allowed, args.out.symm ▸ mapped, by rw [args.out]; exact bound, ?_,
    table, indices, ?_, ?_⟩
  · rw [args.out]
    exact ⟨(read _ _ (by omega)).trans data.base, (read _ _ (by omega)).trans data.position,
      (read _ _ (by omega)).trans data.size,
      fun i lo hi => (untouched i (by omega)).trans (data.clear i lo hi),
      (read _ _ (by omega)).trans data.visit, (read _ _ (by omega)).trans data.arg,
      (read _ _ (by omega)).trans data.last⟩
  · intro i lo hi
    rw [args.out] at lo
    exact (untouched _ hi).trans (writtenOutside (.inr lo))
  intro i off far
  rw [args.sp] at off
  have offRecord : i < mode.output v ∨ mode.output v+184 ≤ i := by
    unfold Mode.output at *
    omega
  exact (away i far).trans ((writtenOutside offRecord).trans (Mode.savedOutside h off))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
