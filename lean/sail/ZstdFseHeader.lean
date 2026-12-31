import VerifierFetch
import ZstdFseVerifier

/-! Execute read_fse through the initial log test. Before the first
  accepted log, only the saved registers are written. Missing input,
  a null data pointer and an excessive log all return through the same
  checked epilogue. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def sp (w : Registers) := w 2-208
def saved (w : Registers) (m : RAM) := applyStores (Spill.saves w (sp w) slots) m
def src (w : Registers) (m : RAM) := readLE m 8 (w 10)
def size (w : Registers) (m : RAM) := readLE m 8 (w 10+8)
def byte (w : Registers) (m : RAM) := readLE m 1 (src w m)
def log (w : Registers) (m : RAM) := byte w m%16+5

structure Input (domain : Nat → Prop) (w : Registers) : Prop where
  fits : ∀ i, w i < 2^64
  room : 208 ≤ w 2
  stack : Mapped domain 208 (sp w)
  cursor : Mapped domain 16 (w 10)
  bound : w 10+16 ≤ 2^64
  above : w 2 ≤ w 10

structure Fixed (w t : Registers) : Prop where
  stack : t 2 = sp w
  kept : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → t i = w i

def initial (w : Registers) (m : RAM) :=
  put (put (put w 2 (sp w)) 9 (size w m)) 21 (src w m)

def Rejected (domain : Nat → Prop) (s : Cpu) (fuel pc : Nat) (w : Registers) (m : RAM) :=
  ∃ r, Preserved w r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+35) pc r (saved w m)

variable {domain : Nat → Prop} {w t : Registers} {m : RAM} {s : Cpu} {fuel pc : Nat}

theorem inside : ∀ x ∈ slots, x.2+8 ≤ 208 := by decide

theorem Input.top (h : Input domain w) : sp w+208 = w 2 := Nat.sub_add_cancel h.room

theorem saved.outside (h : Input domain w) (i : Nat) (away : i < sp w ∨ w 2 ≤ i) :
    saved w m i = m i := by
  have := h.top
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

private theorem reject (h : Input domain w) (link : w 1 = address pc) (fixed : Fixed w t)
    (hit : Link.AtPC text domain s (fuel+20) (ZstdPC.readFse+20) t (saved w m)) :
    Rejected domain s fuel pc w m := by
  let y := put (put t 11 0) 10 0
  have fail := hit.then_tail verifier_image (by decide) (zstd_read_fse.fail rv t)
  have stack : y 2 = sp w := fixed.stack
  have top : y 2+208 = w 2 := by rw [stack, h.top]
  have kept (i : Nat) (q : volatile i = false) (ne : i ≠ 2) (free : i ∉ slots.map Prod.fst) :
      y i = w i := by
    have away : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at q; omega
    simp only [y, put, away, ↓reduceIte]
    exact fixed.kept i q ne free
  refine zstd_read_fse.pop.run verifier_image fail top (h.fits 2) link (by decide) (by decide)
    (by decide) kept ?_
  intro x mem
  have bound := inside x mem
  change _ ∧ Mapped domain 8 (y 2+x.2) ∧ readLE _ 8 (y 2+x.2) = _
  rw [stack]
  exact ⟨bound, fun i lo hi => h.stack i (by omega) (by omega),
    Link.saved_words (size := 208) h.fits inside (by decide) x mem⟩

private theorem length (h : Input domain w) (hit : Link.AtPC text domain s fuel ZstdPC.readFse w m) :
    Link.AtPC text domain s (fuel+14) (if size w m = 0 then ZstdPC.readFse+20 else ZstdPC.readFse+14)
      (put (put w 2 (sp w)) 9 (size w m)) (saved w m) := by
  have := h.top
  have := h.above
  have := h.fits 2
  have := h.bound
  have save : Link.AtPC text domain s (fuel+12) (ZstdPC.readFse+12) (put w 2 (sp w)) (saved w m) := by
    apply hit.then_segment verifier_image (k := 12) (by decide)
    have off : rv.plus (w 2) (2^64-208) = sp w := by simp only [rv, add]; omega
    rw [← Verifier.code, zstd_read_fse.save, off]
    exact Link.Reaches.save (size := 208) (by omega) inside (Link.Reaches.tail _ _ _ _)
  apply save.then_segment verifier_image (k := 2) (by decide)
  rw [← Verifier.code, zstd_read_fse.length, show put w 2 (sp w) 10 = w 10 from rfl,
    show rv.plus (w 10) 8 = w 10+8 from Nat.mod_eq_of_lt (by omega)]
  have count : readLE (saved w m) 8 (w 10+8) = size w m :=
    read_same _ _ (fun i lo hi => saved.outside h i (.inr (by omega)))
  refine Link.Reaches.load (fun i lo hi => h.cursor i (by omega) hi) count ?_
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem pointer (h : Input domain w)
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+14)
      (put (put w 2 (sp w)) 9 (size w m)) (saved w m)) :
    Link.AtPC text domain s (fuel+2) (if src w m = 0 then ZstdPC.readFse+20 else ZstdPC.readFse+16)
      (initial w m) (saved w m) := by
  have := h.above
  apply hit.then_segment verifier_image (k := 2) (by decide)
  rw [← Verifier.code, zstd_read_fse.data,
    show put (put w 2 (sp w)) 9 (size w m) 10 = w 10 from rfl,
    show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt (h.fits _)]
  have data : readLE (saved w m) 8 (w 10) = src w m :=
    read_same _ _ (fun i lo hi => saved.outside h i (.inr (by omega)))
  refine Link.Reaches.load (fun i lo hi => h.cursor i lo (by omega)) data ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem logValue (w : Registers) (m : RAM) : logRegs rv (initial w m) (byte w m) 8 = log w m := by
  have field (op : Alu) (t : Registers) (x : Nat) :
      logRegs op t x 8 = op.plus (op.mask x 15) 5 := rfl
  rw [field, show rv.mask (byte w m) 15 = byte w m%16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
  exact Nat.mod_eq_of_lt (by omega)

theorem zstdReadHeader (h : Input domain w) (hit : Link.AtPC text domain s fuel ZstdPC.readFse w m)
    (link : w 1 = address pc)
    (input : size w m ≠ 0 → src w m ≠ 0 → Mapped domain 1 (src w m) ∧
      (src w m < sp w ∨ w 2 ≤ src w m)) :
    if size w m = 0 ∨ src w m = 0 ∨ w 13 < log w m then Rejected domain s fuel pc w m
    else Link.AtPC text domain s (fuel+20) (ZstdPC.readFse+35)
      (logRegs rv (initial w m) (byte w m)) (saved w m) := by
  have len := length h hit
  by_cases empty : size w m = 0
  · rw [if_pos empty] at len
    rw [if_pos (.inl empty)]
    have full := len.weaken 6
    rw [show 6+(fuel+14) = fuel+20 by omega] at full
    apply reject h link _ full
    refine ⟨rfl, ?_⟩
    intro i q ne free
    have away : i ≠ 9 := by simp [slots] at free; omega
    simp only [put, ne, away, ↓reduceIte]
  rw [if_neg empty] at len
  have ptr := pointer h len
  by_cases null : src w m = 0
  · rw [if_pos null] at ptr
    rw [if_pos (.inr (.inl null))]
    have full := ptr.weaken 4
    rw [show 4+(fuel+14+2) = fuel+20 by omega] at full
    apply reject h link _ full
    refine ⟨rfl, ?_⟩
    intro i q ne free
    have away : i ≠ 9 ∧ i ≠ 21 := by simp [slots] at free; omega
    simp only [initial, put, ne, away, ↓reduceIte]
  rw [if_neg null] at ptr
  obtain ⟨mapped, apart⟩ := input empty null
  have data : readLE (saved w m) 1 (src w m) = byte w m :=
    read_same _ _ (fun i lo hi => saved.outside h i (by omega))
  have step : Link.AtPC text domain s (fuel+20)
      (if w 13 ≥ log w m then ZstdPC.readFse+35 else ZstdPC.readFse+20)
      (logRegs rv (initial w m) (byte w m)) (saved w m) := by
    apply ptr.then_segment verifier_image (k := 4) (by decide)
    rw [← Verifier.code, zstd_read_fse.log, show initial w m 21 = src w m from rfl,
      show rv.plus (src w m) 0 = src w m from Nat.mod_eq_of_lt (read_fits m 8 _)]
    refine Link.Reaches.load mapped data ?_
    dsimp only
    rw [show initial w m 13 = w 13 from rfl, logValue]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rw [if_neg (by omega)] at step
    apply reject h link _ step
    refine ⟨rfl, ?_⟩
    intro i q ne free
    have away : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 21 := by
      simp [slots] at free; simp [volatile] at q; omega
    simp only [logRegs, initial, put, ne, away, ↓reduceIte]
  rw [if_pos (by omega)] at step
  exact step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
