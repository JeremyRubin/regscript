import Zstd.Sequence.ResolveHistory

/-! The zero and decrement arms both read the first distance. Only the
middle two indices may be used to address another array element. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel limit frame first second third : Nat}

theorem lowerDistance (x n delta : Nat) (enough : n ≤ x) (small : x < 2^31)
    (neg : delta = 2^64-n) : rv.addWord x delta = x-n := by
  change addw x delta = _
  unfold addw sx
  split <;> omega

private theorem freshValues (op : Alu) (w : Registers) :
    let r := put (put w 23 (op.addWord (w 23) (2^64-3))) 10 (op.plus (w 18) 0)
    r 10 = op.plus (w 18) 0 ∧ r 23 = op.addWord (w 23) (2^64-3) ∧ ResolveKept w r := by
  refine ⟨rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [put,free,↓reduceIte]

theorem RecentAt.fresh (h : RecentAt domain m frame first second third)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1162) w m) (ptr : w 18 = frame)
    (new : 3 < w 23) (small : w 23 < 2^31) (time : fuel+8 ≤ limit) :
    ResolveResult domain s limit frame w m (w 23-3,first,second) := by
  have := h.fits
  have done := hit.then_tail verifier_image (by decide) (resolveLinked.fresh rv w)
  obtain ⟨base,value,same⟩ := freshValues rv w
  have addr : rv.plus (w 18) 0 = frame := by
    rw [ptr]
    exact Nat.mod_eq_of_lt (by omega)
  have sub := lowerDistance (w 23) 3 (2^64-3) (Nat.le_of_lt new) small rfl
  exact (h.rotate done (base.trans addr) (value.trans sub) (by omega) time).pre same

theorem RecentAt.keep (h : RecentAt domain m frame first second third)
    (slot : RecentSlot domain m (w 2) frame)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1159) w m) (time : fuel+3 ≤ limit) :
    ResolveResult domain s limit frame w m (first,second,third) := by
  have := h.fits
  have := slot.fits
  let r := put (put w 10 (frame+24)) 23 (rv.signed 32 first)
  refine ⟨fuel+3,r,m,time,show rv.signed 32 first = first from if_pos h.low,?_,h,fun _ _ => rfl,?_⟩
  · intro i free
    simp at free
    simp only [r,put,free,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  rw [resolveLinked.keep,show rv.plus (w 2) 16 = w 2+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load slot.slot slot.ptr ?_
  rw [show rv.plus (frame+24) 0 = frame+24 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => h.region i (by omega) (by omega)) h.one
    (Link.Reaches.tail _ _ _ _)

private theorem minusValues (op : Alu) (w : Registers) (frame first : Nat) :
    let r := resolveMinus op w (frame+24) first
    r 10 = op.plus (w 18) 0 ∧ r 23 = op.addWord (op.signed 32 first) (2^64-1) ∧
    ResolveKept w r := by
  refine ⟨rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [resolveMinus,put,free,↓reduceIte]

theorem RecentAt.minus (h : RecentAt domain m frame first second third)
    (slot : RecentSlot domain m (w 2) frame)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1165) w m) (ptr : w 18 = frame)
    (positive : 0 < first) (time : fuel+10 ≤ limit) :
    ResolveResult domain s limit frame w m (first-1,first,second) := by
  have := h.fits
  have := h.low
  have := slot.fits
  let r := resolveMinus rv w (frame+24) first
  have done : Link.AtPC text domain s (fuel+5) (ZstdPC.block+1177) r m := by
    apply hit.then_segment verifier_image (by decide)
    rw [resolveLinked.minus,show rv.plus (w 2) 16 = w 2+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load slot.slot slot.ptr ?_
    rw [show rv.plus (frame+24) 0 = frame+24 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => h.region i (by omega) (by omega)) h.one
      (Link.Reaches.tail _ _ _ _)
  obtain ⟨base,value,same⟩ := minusValues rv w frame first
  rw [ptr,show rv.plus frame 0 = frame from Nat.mod_eq_of_lt (by omega)] at base
  rw [show rv.signed 32 first = first from if_pos h.low,
    lowerDistance _ 1 _ positive h.low rfl] at value
  exact (h.rotate done base value (by omega) time).pre same

theorem RecentAt.pick (h : RecentAt domain m frame first second third)
    (slot : RecentSlot domain m (w 2) frame)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1170) w m) (ptr : w 18 = frame)
    (index : w 11 = 1 ∨ w 11 = 2) (time : fuel+12 ≤ limit) :
    ResolveResult domain s limit frame w m
      ((if w 11 = 1 then second else third),first,if w 11 = 1 then third else second) := by
  have := h.fits
  have := slot.fits
  let selected := if w 11 = 1 then second else third
  let r := resolvePick rv w (frame+24) selected
  have small : selected < 2^31 := by unfold selected; split; exact h.mid; exact h.high
  have same : ResolveKept w r := by
    intro i free
    simp at free
    simp only [r,resolvePick,put,free,↓reduceIte]
  have value : r 23 = selected := if_pos small
  have base : r 10 = frame := by
    change rv.plus (w 18) 0 = _
    rw [ptr]
    exact Nat.mod_eq_of_lt (by omega)
  have done : Link.AtPC text domain s (fuel+7) (if w 11 = 1 then ZstdPC.block+1179 else ZstdPC.block+1177) r m := by
    apply hit.then_segment verifier_image (by decide)
    rw [resolveLinked.pick,show rv.plus (w 2) 16 = w 2+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load slot.slot slot.ptr ?_
    have addr : rv.plus (rv.plus (frame+24) (rv.left (w 11) 2)) 0 = frame+24+4*w 11 := by
      change add (add _ (slli _ _)) _ = _
      simp only [add,slli,Nat.shiftLeft_eq]
      omega
    have read : readLE m 4 (frame+24+4*w 11) = selected := by
      unfold selected
      split
      · rw [show frame+24+4*w 11 = frame+28 by omega,h.two]
      rw [show frame+24+4*w 11 = frame+32 by omega,h.three]
    rw [addr]
    refine Link.Reaches.load (fun i lo hi => h.region i (by omega) (by omega)) read ?_
    dsimp only
    rw [show resolvePick rv w (frame+24) selected 12 = 1 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases one : w 11 = 1
  · rw [if_pos one] at done
    rw [if_pos one,if_pos one]
    rw [show selected = second from if_pos one] at value
    exact (h.install done base value h.mid (by omega)).pre same
  rw [if_neg one] at done
  rw [if_neg one,if_neg one]
  rw [show selected = third from if_neg one] at value
  exact (h.rotate done base value h.high time).pre same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
