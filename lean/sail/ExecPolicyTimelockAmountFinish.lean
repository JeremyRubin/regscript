import ExecPolicyTimelockAmountMath
import ExecPolicyTimelockAmountCode

/-! The five-byte width bound makes both signed 64-bit overflow tests
  pass. Negation of a nonzero magnitude then reaches the abort branch. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {policy pc fuel p table i acc n : Nat} {kind b top : UInt8} {xs : Bytes} {neg : Bool}


def AmountResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy table : Nat) (kind : UInt8) (m : RAM) (out : Option Nat) :=
  match out with
  | none => Answer text domain s v pc m false
  | some amount => ∃ n u, Frame domain v u pc m ∧ u 11 = table ∧ u 12 = amount ∧
      u 18 = kind.toNat ∧ Link.AtPC text domain s n (policy+669) u m

private theorem flag (value : w 12 = n) (limit : w 14 = 2^63) (small : n < 2^63)
    (sign : w 13 = neg.toNat) : amountFlag rv w 14 ≠ 0 := by
  have diff : n ^^^ 2^63 ≠ 0 := by
    intro eq
    have h := congrArg (fun x : Nat => x ^^^ 2^63) eq
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h
    omega
  change (w 13 ||| sltu 0 (w 12 ^^^ w 14)) ≠ 0
  rw [sign, value, limit, sltu, if_pos (Nat.pos_of_ne_zero diff)]
  cases neg <;> decide

private theorem AmountCode.nonneg (code : AmountCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+668) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (value : w 12 = n) (small : n < 2^63) :
    AmountResult text domain s v pc policy table kind m (some n) := by
  have test := code.reject rv w
  rw [if_neg (by rw [value, amountSigned n (by omega)]; omega)] at test
  exact ⟨_, _, frame, ptr, value, op, hit.then_tail image (by decide) test⟩

theorem AmountCode.finish (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+658) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (op : w 18 = kind.toNat)
    (value : w 12 = n) (small : n < 2^63) (sign : w 13 = neg.toNat) :
    AmountResult text domain s v pc policy table kind m (signedAmount neg n) := by
  let t := put (put (put w 14 (2^64-1)) 14 (2^63)) 10 0
  have check : runSegment (loadLinked text 0) rv 4 (policy+658) w =
      if 2^63 < w 12 then .tail (address (policy+855)) t else .tail (address (policy+662)) t :=
    code.cap rv w
  rw [value, if_neg (by omega)] at check
  have cap := hit.then_tail image (by decide) check
  have limit := code.limit rv t
  rw [if_neg (flag (w := t) value rfl small sign)] at limit
  have test := cap.then_tail image (by decide) limit
  let u := amountFlag rv t
  have same : Preserved w u := by
    unfold u amountFlag t
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have live := frame.keep same (a := m) (fun _ _ _ => rfl)
  have path := code.negative u
  have bit : u 13 = neg.toNat := sign
  rw [bit] at path
  cases neg with
  | false =>
    rw [if_pos (by decide)] at path
    simp only [signedAmount, Bool.false_eq_true, false_and, ↓reduceIte]
    exact code.nonneg image (test.then_tail image (by decide) path) live ptr op value small
  | true =>
    rw [if_neg (by decide)] at path
    have next := (test.then_tail image (by decide) path).then_tail image
      (by decide) (code.negate rv u)
    let r := put u 12 (rv.minus 0 (u 12))
    have data : r 12 = (2^64-n)%2^64 := by
      change (0+2^64-u 12)%2^64 = _
      rw [show u 12 = n from value, Nat.zero_add]
    have keep : Frame domain v r pc m := live.put 12 _ (by decide)
    by_cases zero : n = 0
    · rw [zero] at data small ⊢
      rw [signedAmount, if_neg (by simp)]
      exact code.nonneg image next keep ptr op data small
    rw [signedAmount, if_pos ⟨rfl,zero⟩]
    have bad := code.reject rv r
    rw [if_pos (by rw [data, amountSigned _ (by omega)]; omega)] at bad
    exact keep.abort layout image (next.then_tail image (by decide) bad)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
