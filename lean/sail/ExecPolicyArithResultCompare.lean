import ExecPolicyArithResultWord

/-! Equality tests whether XOR vanishes, while less-than compares
  both operands as unsigned 64-bit values. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel addr : Nat} {kind : UInt8} {x y : UInt64}

variable {work : CSource.Charge.Work} {bit : Bool} {start alt : Nat}

private theorem ResultCode.finish (code : ResultCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1062) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (value : w 10 = bit.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.predicate bit) := by
  have step : Link.AtPC text domain s (fuel+9) (policy+216) w (output (base v) m bit.toNat) := by
    apply hit.then_segment image (by decide)
    rw [code.flag, value, stackOffset frame 16 (by decide), stackOffset frame 17 (by decide),
      stackOffset frame 18 (by decide), stackOffset frame 19 (by decide),
      stackOffset frame 20 (by decide), stackOffset frame 21 (by decide),
      stackOffset frame 22 (by decide), stackOffset frame 23 (by decide)]
    iterate 8 refine Link.Reaches.store rfl ?_
    cases bit <;> exact Link.Reaches.tail _ _ _ _
  rw [show ReleaseWords.predicate bit = ReleaseWords.word bit.toNat by cases bit <;> rfl]
  exact Prepared.word frame machine dst step

private theorem equality (x y : UInt64) :
    rv.ltU (rv.xor x.toNat y.toNat) 1 = (x == y).toNat := by
  change (if (x.toNat ^^^ y.toNat) < 1 then 1 else 0) = _
  by_cases eq : x = y
  · rw [eq, Nat.xor_self, if_pos (by decide), beq_self_eq_true]
    rfl
  have nz : x.toNat ^^^ y.toNat ≠ 0 := by
    intro bad
    apply eq
    apply UInt64.toNat_inj.mp
    have same := congrArg (· ^^^ y.toNat) bad
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at same
  rw [if_neg (by omega), beq_eq_false_iff_ne.mpr eq]
  rfl

private theorem lessThan (x y : UInt64) :
    rv.ltU x.toNat y.toNat = (decide (x < y)).toNat := by
  change (if x.toNat < y.toNat then 1 else 0) = _
  by_cases lt : x < y
  · rw [if_pos (UInt64.lt_iff_toNat_lt.mp lt), decide_eq_true lt]
    rfl
  rw [if_neg (mt UInt64.lt_iff_toNat_lt.mpr lt), decide_eq_false lt]
  rfl

theorem ResultCode.eq (code : ResultCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+940) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 10 = y.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.predicate (x == y)) := by
  let n := rv.xor (w 20) (w 10)
  let t := put (put w 10 n) 10 (rv.ltU n 1)
  have next := hit.then_tail image (by decide) (code.equal rv w)
  have value : t 10 = (x == y).toNat := by
    change rv.ltU n 1 = _
    unfold n
    rw [left, right, equality]
  exact code.finish image next ((frame.put 10 n (by decide)).put 10 _ (by decide)) machine dst value

theorem ResultCode.lt (code : ResultCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1061) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 10 = y.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.predicate (x < y)) := by
  let t := put w 10 (rv.ltU (w 20) (w 10))
  have next := hit.then_tail image (by decide) (code.less rv w)
  have value : t 10 = (decide (x < y)).toNat := by
    change rv.ltU (w 20) (w 10) = _
    rw [left, right, lessThan]
  exact code.finish image next (frame.put 10 _ (by decide)) machine dst value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
