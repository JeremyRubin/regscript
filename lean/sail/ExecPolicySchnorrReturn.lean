import ExecPolicyUnary

/-! Callback failure returns directly and never reads the output.
  Either Boolean result, including false, goes through put_bool. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 150000

structure ReturnCode (code : List Insn) (policy : Nat) : Prop where
  status : ∀ w, runSegment code rv 1 (policy+1126) w =
    if w 10 = 0 then .tail (address (policy+988)) w else .tail (address (policy+1127)) w
  value : ∀ op w, runSegment code op 2 (policy+1127) w =
    .read 1 (op.plus (w 2) 543) fun bit =>
      .tail (address (policy+959)) (put w 12 bit)

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy putBool : Nat} {result : Option Bool}

theorem ReturnCode.run (code : ReturnCode (loadLinked text 0) policy)
    (unary : Unary.Code (loadLinked text 0) policy putBool)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (ready : Ready s w (ptr (policy+1126))) (mem : Covers s m domain)
    (active : Active domain v w pc m)
    (status : w 10 = result.isSome.toNat)
    (output : ∀ bit, result = some bit → readLE m 1 (base v+543) = bit.toNat) :
    match (generalizing := false) result with
    | none => Answer text domain s v pc m false
    | some bit => Unary.AtPut text domain s v pc policy putBool m bit := by
  have branch : Link.AtPC text domain s 1
      (if w 10 = 0 then policy+988 else policy+1127) w m := by
    apply image.segment (by decide) ready mem
    rw [code.status]
    split <;> exact Link.Reaches.tail _ _ _ _
  cases result with
  | none =>
    change w 10 = 0 at status
    rw [if_pos status] at branch
    exact active.toFrame.answer layout image branch status
  | some bit =>
    change w 10 = 1 at status
    rw [status, if_neg (by decide)] at branch
    have := active.stack.top
    have := active.stack.fits 2
    have next : Link.AtPC text domain s (1+2) (policy+959) (put w 12 bit.toNat) m := by
      apply branch.then_segment image (by decide)
      rw [code.value, active.sp,
        show rv.plus (base v) 543 = base v+543 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
        (output bit rfl) (.tail _ _ _ _)
    exact unary.transfer image next (active.put 12 _ (by decide)) active.machine active.dest rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
