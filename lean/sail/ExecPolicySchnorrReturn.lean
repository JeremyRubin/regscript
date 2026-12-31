import ExecPolicyVerifyExit

/-! Failure returns without reading the result. A completed callback
  selects either a literal comparison or the register lookup. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 400000

def compareLiteral (op : Alu) (w : Registers) (bit : Nat) :=
  let mask := op.join bit 14
  let diff := op.xor (w 9) mask
  let t := put (put (put w 10 bit) 10 mask) 10 diff
  put t 10 (op.ltU diff 1)

structure ReturnCode (code : List Insn) (policy : Nat) : Prop where
  status : ∀ w, runSegment code rv 1 (policy+1004) w =
    if w 10 = 0 then .tail (address (policy+897)) w else .tail (address (policy+1005)) w
  select : ∀ w, runSegment code rv 2 (policy+1005) w =
    if 13 < w 9 then .tail (address (policy+1115)) (put w 10 13)
    else .tail (address (policy+1007)) (put w 10 13)
  literal : ∀ w, runSegment code rv 5 (policy+1115) w =
    .read 1 (rv.plus (w 2) 543) fun bit =>
      .tail (address (policy+897)) (compareLiteral rv w bit)

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy : Nat} {result : Option Bool}

def Completed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (bit : Bool) : Prop :=
  if v 13 < 14 then
    ∃ n u, Active domain v u pc m ∧ readLE m 1 (base v+543) = bit.toNat ∧
      Link.AtPC text domain s n (policy+1007) u m
  else Answer text domain s v pc m (v 13 == 14 + bit.toNat)

private theorem literalBit (w : Registers) (bit : Bool) (n : Nat) (sel : w 9 = n) :
    compareLiteral rv w bit.toNat 10 = (n == 14 + bit.toNat).toNat := by
  change rv.ltU (rv.xor (w 9) (rv.join bit.toNat 14)) 1 = _
  have mask : rv.join bit.toNat 14 = 14 + bit.toNat := by cases bit <;> rfl
  rw [mask, sel]
  change (if n ^^^ (14 + bit.toNat) < 1 then 1 else 0) = _
  by_cases h : n = 14 + bit.toNat
  · simp [h]
  have ne : n ^^^ (14 + bit.toNat) ≠ 0 := by
    intro eq
    apply h
    simpa [Nat.xor_assoc] using congrArg (· ^^^ (14 + bit.toNat)) eq
  simp [show ¬ n ^^^ (14 + bit.toNat) < 1 by omega, beq_eq_false_iff_ne.mpr h]

theorem ReturnCode.run (code : ReturnCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (ready : Ready s w (ptr (policy+1004))) (mem : Covers s m domain)
    (active : Active domain v w pc m)
    (status : w 10 = result.isSome.toNat)
    (output : ∀ bit, result = some bit → readLE m 1 (base v+543) = bit.toNat) :
    match (generalizing := false) result with
    | none => Answer text domain s v pc m false
    | some bit => Completed text domain s v pc policy m bit := by
  have branch : Link.AtPC text domain s 1
      (if w 10 = 0 then policy+897 else policy+1005) w m := by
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
    let t := put w 10 13
    have live : Active domain v t pc m :=
      ⟨active.toFrame.put 10 _ (by decide), active.machine, active.dest, active.kind, active.reader⟩
    have route := code.select w
    rw [active.dest] at route
    change Completed _ _ _ _ _ _ _ _
    unfold Completed
    split <;> rename_i sel
    · rw [if_neg (by omega)] at route
      exact ⟨_, t, live, output bit rfl, branch.then_tail image (by decide) route⟩
    rw [if_pos (by omega)] at route
    have hit : Link.AtPC text domain s (1+2) (policy+1115) t m :=
      branch.then_tail image (by decide) route
    have := live.stack.top
    have := live.stack.fits 2
    have next : Link.AtPC text domain s (1+2+5) (policy+897)
        (compareLiteral rv t bit.toNat) m := by
      apply hit.then_segment image (by decide)
      rw [code.literal, live.sp,
        show rv.plus (base v) 543 = base v+543 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega))
        (output bit rfl) (.tail _ _ _ _)
    have frame (op : Alu) : Frame domain v (compareLiteral op t bit.toNat) pc m := by
      unfold compareLiteral
      iterate 4 refine Frame.put ?_ _ _ (by decide)
      exact live.toFrame
    exact (frame rv).answer layout image next (literalBit t bit _ live.dest)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
