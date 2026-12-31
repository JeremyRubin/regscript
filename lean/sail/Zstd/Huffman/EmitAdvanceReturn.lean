import Zstd.Huffman.EmitAdvanceCall

/-! Both decoding outcomes use the same epilogue. An empty request
    never loads either descriptor and immediately returns success. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {u v t w : Registers} {m a : RAM} {s : Cpu}
  {base kind pos available fuel pc : Nat}

theorem codedReturn (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+360) t a)
    (h : CallStack domain w) (link : w 1 = address pc) (regs : Protected w t)
    (stack : ∀ i, sp w+8 ≤ i → i < w 2 → a i = saved w m i) :
    ∃ v, Preserved w v ∧ v 10 = t 20 ∧
      Link.AtPC Verifier.text domain s (fuel+16) pc v a := by
  have code : ReturnCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_return
  have fits : t 20 < 2^64 := by
    obtain ⟨_,_,ready,_⟩ := hit
    obtain ⟨word,value,_⟩ := ready.gprs ⟨19,by decide⟩
    change word.toNat = t 20 at value
    rw [← value]
    exact word.isLt
  have result := code.result rv t
  rw [show rv.plus (t 20) 0 = t 20 from Nat.mod_eq_of_lt fits] at result
  have pop := hit.then_tail verifier_image (by decide) result
  have fixed : Protected w (put t 10 (t 20)) :=
    ⟨regs.stack,fun i quiet ne free =>
      (Preserved.put_reg t 10 (t 20) rfl i quiet).trans (regs.kept i quiet ne free)⟩
  apply code.pop.run verifier_image pop (by rw [fixed.stack,h.top]) (h.fits 2) link
    (by decide) (by decide) (by decide) fixed.kept
  intro x mem
  have := h.top
  have := inside x mem
  have := (show ∀ y ∈ slots, 8 ≤ y.2 by decide) x mem
  rw [fixed.stack]
  refine ⟨inside x mem,fun i lo hi => h.stack i (by omega) (by omega),?_⟩
  refine Eq.trans (read_same _ _ ?_) (Link.saved_words (size := 112) (base := sp w)
    (m := m) h.fits inside (by decide) x mem)
  exact fun i lo hi => stack i (by omega) (by omega)

theorem empty (hit : Link.AtPC Verifier.text domain s fuel ZstdPC.emit w m)
    (h : CallStack domain w) (link : w 1 = address pc) (zero : w 13 = 0) :
    ∃ v, Preserved w v ∧ v 10 = 1 ∧
      Link.AtPC Verifier.text domain s (fuel+32) pc v (saved w m) := by
  have run := h.save hit
  rw [if_pos zero] at run
  refine codedReturn run h link ⟨rfl,?_⟩ (m := m) (fun _ _ _ => rfl)
  intro i _ ne free
  have n : i ≠ 20 := by simp [slots] at free; omega
  simp only [put,ne,n,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
