import ExecPolicyTimelockAmountLoop

/-! The high digit may be zero exactly when the preceding digit needs
  a separate sign. A nonzero single-byte input skips the low-digit loop. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open ScriptDecode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {policy pc fuel p table i acc n : Nat} {kind b top : UInt8} {xs : Bytes} {neg : Bool}


theorem splitLast (ne : xs.length ≠ 0) : ∃ ys top, xs = ys ++ [top] := by
  cases rev : xs.reverse with
  | nil =>
    have := congrArg List.length rev
    simp only [List.length_reverse, List.length_nil] at this
    contradiction
  | cons top ys =>
    exact ⟨ys.reverse, top, by rw [← List.reverse_cons, ← rev, List.reverse_reverse]⟩

theorem AmountCode.nonzeroDigit (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+121) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (addr : w 12 = p) (len : w 13 = xs.length+1) (high : w 10 = top.toNat)
    (span : SourceOp.Borrow domain m p (xs ++ [top])) (bound : xs.length ≤ 4)
    (nz : top.toNat%128 ≠ 0) :
    AmountResult text domain s v pc policy table kind m (PolicyNumber.timelockAmount (xs ++ [top])) := by
  have minimal : PolicyNumber.minimal (xs ++ [top]) = true := by
    simp [PolicyNumber.minimal, nz]
  rw [amountLast xs top bound, if_pos minimal]
  let t := put w 14 1
  have step : runSegment (loadLinked text 0) rv 2 (policy+121) w =
      if w 13 ≠ 1 then .tail (address (policy+769)) t else .tail (address (policy+123)) t :=
    code.count rv w
  have live := frame.put 14 1 (by decide)
  by_cases empty : xs.length = 0
  · rw [if_neg (by omega)] at step
    have single := hit.then_tail image (by decide) step
    have next := single.then_tail image (by decide) (code.single rv t)
    rw [List.length_eq_zero_iff.mp empty] at span ⊢
    have done := code.lastByte (i := 0) (acc := 0) layout image next
      ((live.put 15 _ (by decide)).put 14 _ (by decide)) ptr op addr
      (by rw [empty] at len; exact len) high rfl rfl span (by decide) (by decide)
    simpa only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] using done
  rw [if_pos (by omega)] at step
  exact code.startLoop layout image (hit.then_tail image (by decide) step) live ptr op addr
    len high span bound (fun h => empty (List.length_eq_zero_iff.mpr h))

private theorem previousSign (b : UInt8) :
    rv.signedKey (rv.signed 8 b.toNat) ≥ rv.signedKey 0 ↔ ¬ 128 ≤ b.toNat := by
  have flag := (digit.mask b).2.2.2
  simp only [UInt8.le_iff_toNat_le, UInt8.reduceToNat] at flag
  change (if rv.signedKey (rv.signed 8 b.toNat) < rv.signedKey 0 then 1 else 0) =
    (decide (128 ≤ b.toNat)).toNat at flag
  split at flag <;> by_cases h : 128 ≤ b.toNat <;> simp [h] at flag <;> omega

private theorem AmountCode.checkPrevious (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+767) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (addr : w 12 = p) (len : w 13 = (xs ++ [b]).length+1) (high : w 10 = top.toNat)
    (stop : w 14 = p+((xs ++ [b]).length+1))
    (span : SourceOp.Borrow domain m p ((xs ++ [b]) ++ [top]))
    (bound : (xs ++ [b]).length ≤ 4) (zero : top.toNat%128 = 0) :
    AmountResult text domain s v pc policy table kind m
      (PolicyNumber.timelockAmount ((xs ++ [b]) ++ [top])) := by
  have minimal : PolicyNumber.minimal ((xs ++ [b]) ++ [top]) = decide (128 ≤ b.toNat) := by
    simp [PolicyNumber.minimal, zero]
  simp only [amountLast _ _ bound, minimal, decide_eq_true_eq]
  have room := span.room
  simp only [List.length_append, List.length_singleton] at room
  have prev : rv.plus (w 14) (2^64-2) = p+xs.length := by
    rw [stop]
    simp only [List.length_append, List.length_singleton, rv, add]
    omega
  have byte := span.bytes xs.length b (by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.sub_self]
    rfl)
  let t := put w 14 (rv.signed 8 b.toNat)
  have step : Link.AtPC text domain s (fuel+2)
      (if 128 ≤ b.toNat then policy+769 else policy+987) t m := by
    apply hit.then_segment image (by decide)
    rw [code.previous, prev]
    refine Link.Reaches.load (fun k lo hi => span.mapped k (by omega) (by
      simp only [List.length_append, List.length_singleton]
      omega)) byte ?_
    change Link.Reaches _ (if rv.signedKey (rv.signed 8 b.toNat) ≥ rv.signedKey 0 then
      .tail (address (policy+987)) t else .tail (address (policy+769)) t) _ _
    simp only [previousSign]
    by_cases h : 128 ≤ b.toNat
    · rw [if_pos h, if_neg (show ¬ ¬ 128 ≤ b.toNat from fun no => no h)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg h, if_pos h]
    exact Link.Reaches.tail _ _ _ _
  have live : Frame domain v t pc m := frame.put 14 _ (by decide)
  by_cases h : 128 ≤ b.toNat
  · rw [if_pos h] at step ⊢
    exact code.startLoop layout image step live ptr op addr len high span bound (by simp)
  rw [if_neg h] at step ⊢
  exact live.abort layout image step

theorem AmountCode.zeroDigit (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+765) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (addr : w 12 = p) (len : w 13 = xs.length+1) (high : w 10 = top.toNat)
    (stop : w 14 = p+(xs.length+1)) (span : SourceOp.Borrow domain m p (xs ++ [top]))
    (bound : xs.length ≤ 4) (zero : top.toNat%128 = 0) :
    AmountResult text domain s v pc policy table kind m (PolicyNumber.timelockAmount (xs ++ [top])) := by
  let t := put w 15 1
  have step : runSegment (loadLinked text 0) rv 2 (policy+765) w =
      if w 13 = 1 then .tail (address (policy+987)) t else .tail (address (policy+767)) t :=
    code.lone rv w
  have live := frame.put 15 1 (by decide)
  by_cases empty : xs.length = 0
  · rw [if_pos (by omega)] at step
    have bad : PolicyNumber.minimal (xs ++ [top]) ≠ true := by
      simp [PolicyNumber.minimal, List.length_eq_zero_iff.mp empty, zero]
    rw [amountLast xs top bound, if_neg bad]
    exact live.abort layout image (hit.then_tail image (by decide) step)
  rw [if_neg (by omega)] at step
  obtain ⟨ys, b, rfl⟩ := splitLast empty
  exact code.checkPrevious layout image (hit.then_tail image (by decide) step) live
    ptr op addr len high stop span bound zero

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
