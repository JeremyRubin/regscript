import ExecPolicyTimelockAmountLast

/-! Fold the low digits while keeping the end byte for the signed tail.
  The loop never chooses the alternate mask for a zero counter. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ScriptDecode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {policy pc fuel p table i acc n : Nat} {kind b top : UInt8} {xs : Bytes} {neg : Bool}


private theorem lowKept (op : Alu) (w : Registers) (b : Nat) :
    Preserved w (lowDigit op w b) := by
  unfold lowDigit
  iterate 7 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem lowBits (op : Alu) (w : Registers) (b : Nat) :
    let u := lowDigit op w b
    u 14 = op.join (op.left (op.mask (op.plus 0 255) b) (w 15%64)) (w 14) ∧
      u 15 = op.plus (w 15) 8 ∧ u 16 = op.plus (w 16) (2^64-1) ∧
      u 17 = op.plus (w 17) 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem lowFields (op : Alu) (w : Registers) (b : Nat) :
    let u := lowDigit op w b
    u 11 = w 11 ∧ u 18 = w 18 ∧ u 12 = w 12 ∧ u 13 = w 13 ∧ u 10 = w 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem startFields (op : Alu) (w : Registers) :
    let r := put (put w 15 (op.plus 0 0)) 14 (op.plus 0 0)
    let t := put (put r 16 (op.plus (w 13) (2^64-1))) 17 (op.plus (w 12) 0)
    t 11 = w 11 ∧ t 18 = w 18 ∧ t 12 = w 12 ∧ t 13 = w 13 ∧ t 10 = w 10 ∧
      t 14 = op.plus 0 0 ∧ t 15 = op.plus 0 0 ∧
      t 16 = op.plus (w 13) (2^64-1) ∧ t 17 = op.plus (w 12) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem AmountCode.readDigit (code : AmountCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+783) w m)
    (frame : Frame domain v w pc m) (value : w 14 = acc) (shift : w 15 = 8 * i)
    (left : w 16 = xs.length+1) (pos : w 17 = p + i)
    (span : SourceOp.Borrow domain m (p + i) (b::(xs ++ [top])))
    (bound : i+(xs.length+1) ≤ 4) (small : acc < 256 ^ i) :
    ∃ t, Link.AtPC text domain s (fuel+1+9)
        (if xs.length = 0 then policy+786 else policy+783) t m ∧
      Frame domain v t pc m ∧ t 11 = w 11 ∧ t 18 = w 18 ∧ t 12 = w 12 ∧
      t 13 = w 13 ∧ t 10 = w 10 ∧ t 14 = acc + 256 ^ i*b.toNat ∧
      t 15 = 8*(i+1) ∧ t 16 = xs.length ∧ t 17 = p+(i+1) ∧
      acc + 256 ^ i*b.toNat < 256^(i+1) := by
  have test := code.test w
  rw [if_pos (show w 16 ≠ 0 by omega)] at test
  have read := hit.then_tail image (by decide) test
  have room := span.room
  simp only [List.length_cons, List.length_append, List.length_nil] at room
  let t := lowDigit rv w b.toNat
  obtain ⟨word, bits, rem, nextPtr⟩ := lowBits rv w b.toNat
  obtain ⟨assembled, fits⟩ := digit.append b small (by omega)
  rw [show rv.plus 0 255 = 255 from rfl, (digit.mask b).2.1, shift, value, assembled] at word
  have newShift : lowDigit rv w b.toNat 15 = 8*(i+1) := by
    rw [bits, shift]
    exact (Nat.mod_eq_of_lt (by omega : 8 * i+8 < 2^64)).trans (by omega)
  have newCount : lowDigit rv w b.toNat 16 = xs.length := by
    rw [rem, left]
    simp only [rv, add]
    omega
  have newPos : lowDigit rv w b.toNat 17 = p+(i+1) := by
    rw [nextPtr, pos, ← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have step : Link.AtPC text domain s (fuel+1+9)
      (if xs.length = 0 then policy+786 else policy+783) t m := by
    apply read.then_segment image (by decide)
    rw [code.low, pos, show rv.plus (p + i) 0 = p + i from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => span.mapped k lo (by rw [List.length_cons]; omega))
      (span.bytes 0 b rfl) ?_
    dsimp only
    rw [newCount]
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Frame domain v t pc m := frame.keep (lowKept _ _ _) (fun _ _ _ => rfl)
  obtain ⟨tableEq, kindEq, addrEq, lenEq, highEq⟩ := lowFields rv w b.toNat
  exact ⟨t, step, live, tableEq, kindEq, addrEq, lenEq, highEq, word,
    newShift, newCount, newPos, fits⟩

private theorem offsetFields (op : Alu) (w : Registers) :
    let t := put w 15 (op.plus (w 13) (2^64-1))
    t 11 = w 11 ∧ t 18 = w 18 ∧ t 12 = w 12 ∧ t 13 = w 13 ∧ t 10 = w 10 ∧
      t 14 = w 14 ∧ t 15 = op.plus (w 13) (2^64-1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem AmountCode.lastOffset (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+786) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (addr : w 12 = p) (len : w 13 = i+1) (high : w 10 = top.toNat)
    (value : w 14 = acc) (span : SourceOp.Borrow domain m (p + i) [top])
    (bound : i ≤ 4) (small : acc < 256 ^ i) :
    AmountResult text domain s v pc policy table kind m
      (signedAmount (decide (128 ≤ top.toNat)) (acc + 256 ^ i * magnitude [] top)) := by
  have stop := hit.then_tail image (by decide) (code.offset rv w)
  have offset : rv.plus (w 13) (2^64-1) = i := by
    rw [len]
    simp only [rv, add]
    omega
  obtain ⟨tableEq, kindEq, addrEq, lenEq, highEq, valueEq, shift⟩ := offsetFields rv w
  exact code.lastByte (i := i) layout image stop (frame.put 15 _ (by decide))
    (tableEq.trans ptr) (kindEq.trans op) (addrEq.trans addr) (lenEq.trans len)
    (highEq.trans high) (valueEq.trans value) (shift.trans offset) span bound small

private theorem AmountCode.loop (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+783) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (addr : w 12 = p) (len : w 13 = i+xs.length+1) (high : w 10 = top.toNat)
    (value : w 14 = acc) (shift : w 15 = 8 * i) (left : w 16 = xs.length)
    (pos : w 17 = p + i) (span : SourceOp.Borrow domain m (p + i) (xs ++ [top]))
    (bound : i+xs.length ≤ 4) (small : acc < 256 ^ i) (nonempty : xs ≠ []) :
    AmountResult text domain s v pc policy table kind m
      (signedAmount (decide (128 ≤ top.toNat)) (acc + 256 ^ i * magnitude xs top)) := by
  induction xs generalizing i acc w fuel with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.cons_append] at span
    rw [List.length_cons] at len left bound
    obtain ⟨t, step, live, tableEq, kindEq, addrEq, lenEq, highEq, word,
      newShift, newCount, newPos, fits⟩ :=
      code.readDigit image hit frame value shift left pos span bound small
    have tail := span.tail
    rw [Nat.add_assoc] at tail
    have table' := tableEq.trans ptr
    have kind' := kindEq.trans op
    have addr' := addrEq.trans addr
    have len' := lenEq.trans len
    have high' := highEq.trans high
    rw [magnitude, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.add_assoc]
    by_cases done : bs.length = 0
    · rw [if_pos done] at step
      have empty := List.length_eq_zero_iff.mp done
      subst bs
      exact code.lastOffset (i := i+1) layout image step live table' kind' addr' len'
        high' word tail (by omega) fits
    rw [if_neg done] at step
    have size : t 13 = i+1+bs.length+1 := (show t 13 = _ from len').trans (by omega)
    exact ih (i := i+1) (acc := acc + 256 ^ i*b.toNat)
      step live table' kind' addr' size high' word
      newShift newCount newPos tail (by omega) fits (fun h => done (List.length_eq_zero_iff.mpr h))

theorem AmountCode.startLoop (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+769) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (addr : w 12 = p) (len : w 13 = xs.length+1) (high : w 10 = top.toNat)
    (span : SourceOp.Borrow domain m p (xs ++ [top])) (bound : xs.length ≤ 4)
    (nonempty : xs ≠ []) :
    AmountResult text domain s v pc policy table kind m
      (signedAmount (decide (128 ≤ top.toNat)) (magnitude xs top)) := by
  have entered := hit.then_tail image (by decide) (code.start rv w)
  have left : rv.plus (w 13) (2^64-1) = xs.length := by
    rw [len]
    simp only [rv, add]
    omega
  have first : rv.plus (w 12) 0 = p := by
    rw [addr]
    exact Nat.mod_eq_of_lt (by have := span.room; omega)
  have room : 0+xs.length ≤ 4 := by omega
  obtain ⟨tableEq, kindEq, addrEq, lenEq, highEq, zero, bits, rem, pos⟩ := startFields rv w
  have done := code.loop (i := 0) (acc := 0) (p := p) layout image entered
    ((((frame.put 15 _ (by decide)).put 14 _ (by decide)).put 16 _ (by decide)).put 17 _ (by decide))
    (tableEq.trans ptr) (kindEq.trans op) (addrEq.trans addr) (by rw [Nat.zero_add]; exact lenEq.trans len)
    (highEq.trans high) zero bits (rem.trans left) (pos.trans first) span room (by decide) nonempty
  simpa only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] using done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
