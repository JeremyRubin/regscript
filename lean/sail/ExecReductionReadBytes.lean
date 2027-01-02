import ExecReductionReadCode
import WalkOperandFields

/-! The source byte doubles as the constant on the scalar path. Both
  byte reads leave the operand descriptors and saved registers intact. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionRead

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte source p len : Nat}
  {src flags : UInt8} {rest : List UInt8}

theorem missing (code : ReductionRead (loadLinked text 0) start byte source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+403) w m)
    (active : ByteCaller domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have test := code.first w
  rw [if_pos zero] at test
  exact active.failed layout image (hit.then_tail image (by decide) test) zero

theorem run (code : ReductionRead (loadLinked text 0) start byte source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+403) w m)
    (active : ByteCaller domain v w pc m) (one : w 10 = 1)
    (mapped : Mapped domain 1648 (base v))
    (flag : readLE m 1 (base v+1558) = flags.toNat) :
    ∃ u n, ByteCaller domain v u pc m ∧
      (if flags.toNat < 128 then u 10 = flags.toNat ∧ Link.AtPC text domain s n (start+407) u m
       else Link.AtPC text domain s n (start+512) u m) := by
  have first := code.first w
  rw [one, if_neg (by decide)] at first
  have := active.stack.top
  have := active.stack.fits 2
  have read := hit.then_tail image (by decide) first
  let u := put w 10 (rv.signed 8 flags.toNat)
  have held : ByteCaller domain v u pc m := active.temp 10 _ (by decide)
  obtain ⟨sign, mask, _⟩ := WalkBatch.Equality.tag_bits flags
  have test : Link.AtPC text domain s (fuel+3)
      (if flags.toNat < 128 then start+406 else start+512) u m := by
    apply read.then_segment image (k := 2) (by decide)
    rw [code.kind, active.sp,
      show rv.plus (base v) 1558 = base v+1558 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) flag ?_
    change Link.Reaches domain (if rv.signedKey (rv.signed 8 flags.toNat) < rv.signedKey 0
      then _ else _) _ _
    split <;> rename_i signed
    · rw [if_neg (sign.mp signed)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (Decidable.not_not.mp (mt sign.mpr signed))]
    exact Link.Reaches.tail _ _ _ _
  by_cases scalar : flags.toNat < 128
  · rw [if_pos scalar] at test
    have step := test.then_tail image (by decide) (code.scalar rv u)
    refine ⟨_, fuel+4, held.temp 10 (rv.mask (u 10) 255) (by decide), ?_⟩
    rw [if_pos scalar]
    exact ⟨mask, step⟩
  rw [if_neg scalar] at test
  exact ⟨u, fuel+3, held, by rw [if_neg scalar]; exact test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionRead
