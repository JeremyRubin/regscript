import ExecPolicyPairBoolCode

/-! Boolean operators branch directly to the appropriate truth scan. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel i j putBool : Nat} {xs ys : Bytes}

theorem BoolCode.start (code : BoolCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+122) w m)
    (active : Active domain v w pc m) (first : Span domain v m 16 i xs) :
    ∃ t, Active domain v t pc m ∧ t 10 = i ∧ t 11 = xs.length ∧
      Link.AtPC text domain s (fuel+4) (if v 12 = 8 then policy+126 else policy+563) t m := by
  have := active.stack.top
  have := active.stack.fits 2
  refine ⟨put (put (put w 10 i) 11 xs.length) 12 8,
    ((active.temp rfl).temp rfl).temp rfl,rfl,rfl,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.select, active.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) first.pointer ?_
  refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega)) first.size ?_
  dsimp only
  rw [active.kind,show rv.plus 0 8 = 8 from rfl,ite_not]
  by_cases tag : v 12 = 8
  · rw [if_pos (show v 12 = put (put (put w 10 i) 11 xs.length) 12 8 12 from tag),if_pos tag]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (show v 12 ≠ put (put (put w 10 i) 11 xs.length) 12 8 12 from tag),if_neg tag]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
