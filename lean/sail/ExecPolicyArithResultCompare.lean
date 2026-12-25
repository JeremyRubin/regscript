import ExecPolicyArithResultWord

/-! The packed pool pointer chooses eight-byte predicates.
  Equality tests whether XOR vanishes, while less-than compares
  both operands as unsigned 64-bit values. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel addr : Nat} {kind : UInt8} {x y : UInt64}

variable {work : CSource.Charge.Work} {bit : Bool} {start alt : Nat}

private theorem packedCheck.run (check : packedCheck (loadLinked text 0) policy start alt)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+start) w m)
    (data : VerifyMachine domain v m work) (machine : w 8 = v 10) :
    Link.AtPC text domain s (fuel+2) (policy+start+2) (put w 10 (readLE m 8 (v 10+352))) m := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [check, machine, show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) rfl ?_
  rw [if_neg data.packed]
  exact Link.Reaches.tail _ _ _ _

private def pad (v : Registers) (m : RAM) := WriteWord.chunk m (base v+16) 0 0

private theorem padding.reaches (frame : Frame domain v w pc m) (t : Registers) :
    Link.Reaches domain (padding rv (w 2) (.tail (address (policy+1186)) t)) m
      ⟨address (policy+1186), t, pad v m⟩ := by
  unfold padding
  rw [stackOffset frame 16 (by decide), stackOffset frame 17 (by decide),
    stackOffset frame 18 (by decide), stackOffset frame 19 (by decide)]
  iterate 4 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

private theorem ResultCode.finish (code : ResultCode (loadLinked text 0) bytes addr policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1186) w (pad v m))
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (value : w 10 = bit.toNat) :
    Prepared text domain s v pc policy m (ReleaseWords.predicate bit) := by
  have step : Link.AtPC text domain s (fuel+5) (policy+287) w (output (base v) m bit.toNat true) := by
    apply hit.then_segment image (by decide)
    rw [code.flag, value, stackOffset frame 20 (by decide), stackOffset frame 21 (by decide),
      stackOffset frame 22 (by decide), stackOffset frame 23 (by decide)]
    iterate 4 refine Link.Reaches.store rfl ?_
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

theorem ResultCode.eq (code : ResultCode (loadLinked text 0) bytes addr policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1153) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 19 = y.toNat) (data : VerifyMachine domain v m work) :
    Prepared text domain s v pc policy m (ReleaseWords.predicate (x == y)) := by
  have branch := code.eqMode.run image hit data machine
  let r := put w 10 (readLE m 8 (v 10+352))
  let n := rv.xor (w 20) (w 19)
  let t := put (put r 10 n) 10 (rv.ltU n 1)
  have active : Frame domain v r pc m := frame.put 10 _ (by decide)
  have next : Link.AtPC text domain s (fuel+2+7) (policy+1186) t (pad v m) := by
    apply branch.then_segment image (by decide)
    rw [code.equal]
    exact padding.reaches active _
  have value : t 10 = (x == y).toNat := by
    change rv.ltU n 1 = _
    unfold n
    rw [left, right, equality]
  exact code.finish image next ((active.put 10 n (by decide)).put 10 _ (by decide)) machine dst value

theorem ResultCode.lt (code : ResultCode (loadLinked text 0) bytes addr policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1179) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10) (dst : w 9 = v 13)
    (left : w 20 = x.toNat) (right : w 19 = y.toNat) (data : VerifyMachine domain v m work) :
    Prepared text domain s v pc policy m (ReleaseWords.predicate (x < y)) := by
  have branch := code.ltMode.run image hit data machine
  let r := put w 10 (readLE m 8 (v 10+352))
  let t := put r 10 (rv.ltU (w 20) (w 19))
  have active : Frame domain v r pc m := frame.put 10 _ (by decide)
  have next : Link.AtPC text domain s (fuel+2+5) (policy+1186) t (pad v m) := by
    apply branch.then_segment image (by decide)
    rw [code.less]
    exact padding.reaches active _
  have value : t 10 = (decide (x < y)).toNat := by
    change rv.ltU (w 20) (w 19) = _
    rw [left, right, lessThan]
  exact code.finish image next (active.put 10 _ (by decide)) machine dst value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
