import Zstd.Paged.MatchPairVerifier
import Zstd.Paged.MatchCopyState

/-! A short match covers its destination by two equal-width calls.
    The copies can overlap each other but never their own source. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier
variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}
variable {dst src n k width step : Nat}

private theorem copyLast (span : Span domain dst src dist n) (regs : CopyRegs w t dst dist n)
    (source : t 21 = src) (offset : t 25 = n-width) (amount : t 22 = width)
    (short : n ≤ dist) (fits : width ≤ n) (positive : 0 < width)
    (hit : Resume domain s (ZstdPC.copy+189) t m) :
    Link.ThroughMemory text domain (Done domain w
      (Link.moveBytes m (dst+(n-width)) (src+(n-width)) width)) s := by
  obtain ⟨_,go⟩ := hit.then_tail (by decide) (pairCode.last _ _)
  let a := endArgs rv t
  have := span.room
  have := span.bound
  have := span.narrow
  have := span.apart
  have target : a 10 = dst+(n-width) := by
    change rv.plus (t 20) (t 25) = _
    rw [regs.dst,offset]
    exact Nat.mod_eq_of_lt (by omega)
  have fromSrc : a 11 = src+(n-width) := by
    change rv.plus (t 21) (t 25) = _
    rw [source,offset]
    exact Nat.mod_eq_of_lt (by omega)
  have size : a 12 = width := by
    change rv.plus (t 22) 0 = _
    rw [amount]
    exact Nat.mod_eq_of_lt (by omega)
  have next : CopyRegs w a dst dist n := regs.keep (by
    intro j free; simp at free; simp only [a,endArgs,put,free,↓reduceIte])
  apply span.call go pairCode.lastCall target fromSrc size (by omega) (by omega)
    (.inl (by omega)) (by omega)
  intro back r ready ram same
  exact .done ⟨r,(next.restore same).held,.inl ⟨ready,ram⟩⟩

private theorem widthSub (x k delta : Nat) (neg : delta = 2^64-k)
    (fits : k ≤ x) (small : x < 2^31) : rv.addWord x delta = x-k := by
  change addw x delta = _
  unfold addw sx
  split <;> omega

private theorem Lane.resume (lane : Lane) (ready : Ready s r (ptr (ZstdPC.copy+lane.pc+4+2)))
    (ram : Covers s m domain) :
    Resume domain s (ZstdPC.copy+189) (lane.after rv r) m := by
  by_cases two : lane = .w2
  · subst lane; exact .inl ⟨ready,ram⟩
  have hit : Resume domain s (ZstdPC.copy+lane.pc+6) r m := .inl ⟨ready,ram⟩
  exact .inr (hit.then_tail (by simp [Lane.steps,two]) (pairCode.next lane _ _))

theorem copyPair (span : Span domain dst src dist n)
    (regs : CopyRegs w t dst dist n) (source : t 21 = src)
    (short : n ≤ dist) (before : t 25 = n-2)
    (lane : Lane) (fits : lane.width ≤ n) (cover : n ≤ 2*lane.width)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+lane.pc) t m) :
    Link.ThroughMemory text domain (Done domain w (period m dst src dist n)) s := by
  have := span.live
  have := span.room
  have := span.bound
  have := span.narrow
  have apart := span.apart
  rw [← period.ends m short (by omega) fits cover]
  let a := lane.args rv t
  have call := hit.then_tail verifier_image (by decide) (pairCode.first lane _ _)
  have dstEq : a 10 = dst := by
    change rv.plus (t 20) 0 = _
    rw [regs.dst]
    exact Nat.mod_eq_of_lt (by omega)
  have srcEq : a 11 = src := by
    change rv.plus (t 21) 0 = _
    rw [source]
    exact Nat.mod_eq_of_lt (by omega)
  have widthEq : a 12 = lane.width := by cases lane <;> rfl
  have saved : CopyRegs w a dst dist n := regs.keep (by
    intro j free; simp at free; simp only [a,Lane.args,put,free,↓reduceIte])
  apply span.call call (pairCode.firstCall lane) dstEq srcEq widthEq (by omega) (by omega)
    (.inl (by omega)) (by omega)
  intro back r ready ram same
  have next := saved.restore same
  have input : r 21 = src := (same 21 (by decide) rfl).trans source
  have width : r 22 = lane.width := (same 22 (by decide) rfl).trans widthEq
  have go := lane.resume ready ram
  by_cases two : lane = .w2
  · subst lane
    exact copyLast span next input ((same 25 (by decide) rfl).trans before)
      width short fits (by omega) go
  rw [Lane.after,if_neg two,next.n,widthSub _ _ _ rfl fits (by omega)] at go
  exact copyLast (t := put r 25 (n-lane.width)) span (next.keep (by
      intro j free; simp at free; simp only [put,free,↓reduceIte])) input rfl width short fits (by omega) go

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
