import ExecPolicyPairRun

/-! Read the first descriptor after resolving both operand selectors. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

structure BoolCode (code : List Insn) (policy : Nat) : Prop where
  select : ∀ op w, runSegment code op 4 (policy+122) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 8 (op.plus (w 2) 24) fun n =>
      let t := put (put (put w 10 ptr) 11 n) 12 (op.plus 0 8)
      if w 18 ≠ t 12 then .tail (address (policy+574)) t else .tail (address (policy+126)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
