import ExecSegmentCount
import ExecSegmentSelectCode
import ExecSegmentPluralCode
import ExecSegmentSingleCode

/-! CHAIN and JOIN take different entries into a common selector traversal. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier SegmentOp

structure LoopCode (code : List Insn) (start appendPC source : Nat) (route : Route) : Prop where
  layout : SegmentOp.Layout code start route.form
  charge : SegmentOp.ChargeCode code start route
  select : SegmentOp.SelectCode code start appendPC route
  app : SegmentOp.AppendCode code appendPC
  plural : SegmentOp.PluralCode code appendPC
  single : SegmentOp.SingleCode code appendPC source

structure SegmentCode (code : List Insn) (header start source : Nat) : Prop where
  count : SegmentOp.CountCode code header
  list : SegmentOp.ListCode code start
  countedPush : SegmentOp.Push code header .plain
  listPush : SegmentOp.Push code start .plain
  loops : ∃ appendPC, LoopCode code (header+7) appendPC source .counted ∧
    LoopCode code start appendPC source .list

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
