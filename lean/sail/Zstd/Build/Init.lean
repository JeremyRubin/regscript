import VerifierFetch
import Zstd.Build.InitStep
import Zstd.Build.InitVerifier

/-! Execute the linked initialization loop through the transition to
    symbol spreading. The frequency input is separate from both writes,
    so subsequent iterations can still read the original distribution. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

set_option maxHeartbeats 500000

variable {text : List Nat} {domain : Nat → Prop} {w t : Registers} {m a : RAM}
  {s : Cpu} {log fuel start : Nat} {freq done : List Int}

private theorem InitCode.loop (code : InitCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Frame domain w log freq) (data : Frequencies w m freq)
    (rest : List Int) (eq : freq = done ++ rest)
    (regs : InitRegs w t log (high log done) done.length)
    (mem : InitData w m log done a)
    (hit : Link.AtPC text domain s fuel (start+(if rest = [] then 29 else 18)) t a) :
    ∃ k r b, Link.AtPC text domain s (fuel+k) (start+29) r b ∧
      InitRegs w r log (high log freq) freq.length ∧ InitData w m log freq b := by
  induction rest generalizing done t a fuel with
  | nil =>
    rw [List.append_nil] at eq
    subst done
    exact ⟨0,t,a,hit,regs,mem⟩
  | cons f fs ih =>
    rw [if_neg (by simp)] at hit
    have item := mem.item h data eq
    obtain ⟨k,u,next,step⟩ := code.step image h regs item hit
    have flag : (freq.length = done.length+1) = (fs = []) := by simp [eq]
    simp only [flag] at step
    have eq' : freq = (done ++ [f]) ++ fs := by simp [eq]
    have regs' : InitRegs w u log (high log (done ++ [f])) (done ++ [f]).length := by
      rw [high_step,List.length_append,List.length_singleton]
      exact next
    obtain ⟨j,r,b,out,regs',mem'⟩ := ih eq' regs' (mem.advance h item) step
    exact ⟨k+j,r,b,by rw [← Nat.add_assoc]; exact out,regs',mem'⟩

theorem initTable (h : Frame domain w log freq) (data : Frequencies w m freq)
    (hit : Link.AtPC Verifier.text domain s fuel ZstdPC.buildFse w m) :
    ∃ k t a, Link.AtPC Verifier.text domain s (fuel+k) (ZstdPC.buildFse+29) t a ∧
      Fixed w t log ∧ t 15 = (positive freq).length ∧
      Counters w a (freq.map Int.natAbs).toArray ∧
      Symbols w a (positive freq).length (rare freq) ∧ Outside w log m a := by
  obtain ⟨u,init,first⟩ := zstd_build_init.beginLoop verifier_image h hit
  have mem : InitData w m log [] m :=
    ⟨by simp [rare],by simp,by simp [Symbols,rare],fun _ _ _ => rfl⟩
  have pos : freq ≠ [] := List.ne_nil_of_length_pos h.nonempty
  obtain ⟨k,t,a,out,regs,filled⟩ := zstd_build_init.loop verifier_image h data
    freq (done := []) rfl init mem (by rw [if_neg pos]; exact first)
  have highEq : high log freq = (positive freq).length := by
    unfold high
    have := h.valid.total
    omega
  refine ⟨13+k,t,a,by rw [← Nat.add_assoc]; exact out,regs.toFixed,
    regs.high.trans highEq,?_,highEq ▸ filled.tail,filled.keep⟩
  intro i x lookup
  rw [List.getElem?_toArray,List.getElem?_map] at lookup
  cases found : freq[i]? with
  | none => simp [found] at lookup
  | some f =>
    simp [found] at lookup
    exact (filled.next i f found).trans lookup

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
