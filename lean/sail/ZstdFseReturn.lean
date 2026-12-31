import ZstdFseInitState
import ZstdFseReturnVerifier
import ZstdFseStoreFinish
import ZstdFseStoreVerifier

/-! The log and local frequencies may already have been written on a
    late error. Only the eleven spill slots must survive until return.
    Both short reads and a successful builder use the same epilogue. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def SpillsIntact (w : Registers) (m a : RAM) :=
  ∀ i, sp w+120 ≤ i → i < w 2 → a i = saved w m i

def Returned (domain : Nat → Prop) (s : Cpu) (fuel pc : Nat) (w : Registers)
    (a : RAM) (value : Nat) :=
  ∃ r, Preserved w r ∧ r 10 = value ∧ Link.AtPC text domain s fuel pc r a

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers} {m a : RAM}
  {fuel pc off : Nat}

theorem SpillsIntact.ofLoop (logOut : w 2 ≤ w 12)
    (keep : ∀ i, i < sp w+14 ∨ sp w+120 ≤ i → a i = initRAM w m i) :
    SpillsIntact w m a := fun i lo hi =>
  (keep i (.inr lo)).trans (initRAM.keep w m i (.inr lo) (by omega))

private theorem returnValue (h : Input domain w) (link : w 1 = address pc)
    (fixed : Fixed w t) (mem : SpillsIntact w m a)
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+22) t a) :
    Returned domain s (fuel+13) pc w a (t 10) := by
  have top : t 2+208 = w 2 := by rw [fixed.stack,h.top]
  refine zstd_read_fse.pop.run verifier_image hit top (h.fits 2) link (by decide) (by decide)
    (by decide) fixed.kept ?_
  intro x inSlots
  have bound := inside x inSlots
  have low : 120 ≤ x.2 := (show ∀ x ∈ slots, 120 ≤ x.2 by decide) x inSlots
  change _ ∧ Mapped domain 8 (t 2+x.2) ∧ readLE _ 8 (t 2+x.2) = _
  rw [fixed.stack] at top ⊢
  refine ⟨bound, fun i lo hi => h.stack i (by omega) (by omega), ?_⟩
  exact (read_same _ _ (fun i lo hi => mem i (by omega) (by omega))).trans
    (Link.saved_words (size := 208) h.fits inside (by decide) x inSlots)

private theorem returnFlag (h : Input domain w) (link : w 1 = address pc)
    (fixed : Fixed w t) (mem : SpillsIntact w m a)
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+21) t a) (fits : t 11 < 2^64) :
    Returned domain s (fuel+14) pc w a (t 11) := by
  have step := zstd_fse_result rv t
  rw [show rv.plus (t 11) 0 = t 11 from Nat.mod_eq_of_lt fits] at step
  have next := hit.then_tail verifier_image (by decide) step
  apply returnValue h link (t := put t 10 (t 11)) _ mem next
  exact ⟨fixed.stack,fun i q ne free =>
    (Preserved.put_reg t 10 (t 11) rfl i q).trans (fixed.kept i q ne free)⟩

theorem rejectLate (h : Input domain w) (link : w 1 = address pc)
    (fixed : Fixed w t) (mem : SpillsIntact w m a)
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+off) t a)
    (bad : off = 20 ∨ off = 21 ∧ t 11 = 0) :
    Returned domain s (fuel+15) pc w a 0 := by
  rcases bad with rfl | ⟨rfl,zero⟩
  · have next := hit.then_tail verifier_image (by decide) (zstd_read_fse.fail rv t)
    let y := put (put t 11 0) 10 0
    apply returnValue h link (t := y) _ mem next
    have same : Preserved t y :=
      (Preserved.put_reg t 11 0 rfl).trans (Preserved.put_reg _ 10 0 rfl)
    exact ⟨fixed.stack,fun i q ne free => (same i q).trans (fixed.kept i q ne free)⟩
  have step := hit.weaken 1
  rw [Nat.add_comm 1 fuel] at step
  have res := returnFlag h link fixed mem step (by omega)
  rwa [zero] at res

theorem returnAfterBuilder (h : Input domain w) (link : w 1 = address pc)
    (fixed : Fixed w t) (mem : SpillsIntact w m a)
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+191) u a)
    (restores : Restores (buildRegs t ZstdPC.readFse) u) :
    Returned domain s (fuel+16) pc w a 1 := by
  have step := zstd_fse_store.afterBuilder verifier_image hit
  apply returnFlag h link (t := put u 11 1) _ mem step (by change 1 < 2^64; decide)
  refine ⟨(restores 2 (by decide) rfl).trans fixed.stack,?_⟩
  intro i q ne free
  have away : i ≠ 1 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [slots] at free; simp [volatile] at q; omega
  rw [put,if_neg away.2.1,restores i away.1 q]
  simp only [buildRegs,put,away,↓reduceIte]
  exact fixed.kept i q ne free

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
