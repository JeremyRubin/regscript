import ExecStreamDigestLoop

/-! Both framing choices load the installed service context and jump to
  the same indirect call. The unframed branch borrows the input table
  directly, while the framed branch borrows the completed pair table. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier SegmentOp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel sp ptr i n p table : Nat} {svc : Link.Services} {x : Bytes} {parts : List Bytes}
  {framed : Bool}

namespace Digest

theorem input (stack : Mapped domain 3800 sp) (room : sp+3800 < 2^64)
    (data : Descriptors domain m ptr parts (Safe sp))
    (lo : sp+49 ≤ ptr) (hi : ptr+16*parts.length ≤ sp+3288) :
    Link.DigestInput domain m ptr (sp+17) parts := by
  refine ⟨by omega, fun i l h => stack i (by omega) (by omega), by omega,
    fun i l h => stack i (by omega) (by omega), .inr (by omega), ?_⟩
  intro j bs found
  obtain ⟨p, addr, len, source, _, ok⟩ := data j bs found
  exact ⟨p, addr, len, source, by unfold Safe at ok; omega⟩

theorem request (code : DigestCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+442) w m)
    (stack : Mapped domain 3800 sp) (room : sp+3800 < 2^64) (base : w 2 = sp)
    (count : w 18 = parts.length) (bound : parts.length ≤ 64) (size : w 11 = 8*parts.length)
    (framing : rv.mask (w 15) 1 = framed.toNat)
    (data : Descriptors domain m (sp+192) parts (Names sp))
    (pointer : w 10 = table) (slots : Mapped domain 72 table)
    (fits : table+72 ≤ 2^64) (context : readLE m 8 table = svc.user)
    (away : table+72 ≤ sp ∨ sp+3800 ≤ table) :
    let args := if framed then pairs parts else parts
    ∃ t a n, Link.AtPC text domain s n (start+538) t a ∧
      Preserved w t ∧ t 10 = svc.user ∧ t 14 = w 14 ∧ t 13 = sp+17 ∧
      t 12 = args.length ∧ Link.DigestInput domain a (t 11) (t 13) args ∧ Outside sp a m := by
  let u := framingRegs rv w
  have kept : Preserved w u := .put_reg _ _ _ rfl
  have branch := code.framing rv w
  rw [framing] at branch
  have read : Mapped domain 8 table := fun k lo hi => slots k lo (by omega)
  have addr : rv.plus table 0 = table := Nat.mod_eq_of_lt (by omega)
  have dst : rv.plus (w 2) 17 = sp+17 := by rw [base]; exact Nat.mod_eq_of_lt (by omega)
  cases framed with
  | false =>
    rw [if_pos (by decide)] at branch
    let t := plainRegs rv u svc.user
    have start_ : Link.AtPC text domain s (fuel+2) (start+534) u m :=
      hit.then_tail image (by decide) branch
    have done : Link.AtPC text domain s (fuel+2+4) (start+538) t m := by
      apply start_.then_segment image (by decide)
      rw [code.plain, show u 10 = table from pointer, addr]
      exact Link.Reaches.load read context (.tail _ _ _ _)
    have held : Preserved u t := by
      unfold t plainRegs
      iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    have iter : t 12 = parts.length := by
      change rv.plus (w 18) 0 = _
      rw [count]
      exact Nat.mod_eq_of_lt (by omega)
    have ptr : t 11 = sp+192 := by
      change rv.plus (w 2) 192 = _
      rw [base]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨t,m,_,done,kept.trans held,rfl,rfl,dst,iter,?_,fun _ _ => rfl⟩
    rw [ptr, show t 13 = sp+17 from dst]
    apply input stack room _ (by omega) (by simp; omega)
    intro j bs found
    obtain ⟨p, addr, width, source, size, ok⟩ := data j bs found
    exact ⟨p, addr, width, source, size, by unfold Safe; unfold Names at ok; omega⟩
  | true =>
    rw [if_neg (by decide)] at branch
    have start_ : Link.AtPC text domain s (fuel+2) (start+444) u m :=
      hit.then_tail image (by decide) branch
    obtain ⟨q, a, ticks, ready, fixed, ptr, target, same, spans⟩ :=
      frame code image start_ stack room base count bound size data
    let t := framedRegs rv q svc.user
    have done : Link.AtPC text domain s (ticks+5) (start+538) t a := by
      apply ready.then_segment image (by decide)
      rw [code.framed, ptr, show u 10 = table from pointer, addr]
      exact Link.Reaches.load read ((read_same _ _ fun j lo hi =>
        same j (by omega)).trans context) (.tail _ _ _ _)
    have held : Preserved q t := by
      unfold t framedRegs
      iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    have stable := kept.trans fixed
    have iter : t 12 = (pairs parts).length := by
      change rv.left (q 18) 1 = _
      rw [stable 18 rfl, count, pairs.length]
      simp only [rv, slli, Nat.shiftLeft_eq]
      omega
    have arg : t 11 = sp+1240 := by
      change rv.plus (q 2) 1240 = _
      rw [stable 2 rfl, base]
      exact Nat.mod_eq_of_lt (by omega)
    have out : t 13 = sp+17 := by
      change rv.plus (q 2) 17 = _
      rw [stable 2 rfl, dst]
    refine ⟨t,a,_,done,stable.trans held,rfl,target,out,iter,?_,same⟩
    rw [arg, out]
    exact input stack room spans (by omega) (by simp only [↓reduceIte, pairs.length]; omega)

end Digest

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
