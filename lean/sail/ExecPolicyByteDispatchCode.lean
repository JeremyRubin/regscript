import ExecPolicyByteState

/-! The dispatch debit pays for each byte operation. The handler
  loads the first length and selects the larger output width. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

structure DispatchCode (code : List Insn) (policy : Nat) : Prop where
  left : ∀ op w, runSegment code op 1 (policy+259) w =
    .read 8 (op.plus (w 2) 584) fun x => .tail (address (policy+260)) (put w 11 x)
  sizes : ∀ op w, runSegment code op 2 (policy+260) w =
    let t := put w 13 (op.plus (w 11) 0)
    if w 10 < w 11 then .tail (address (policy+263)) t else .tail (address (policy+262)) t
  right : ∀ op w, runSegment code op 1 (policy+262) w =
    .tail (address (policy+263)) (put w 13 (op.plus (w 10) 0))
  reverse : ∀ op w, runSegment code op 2 (policy+263) w =
    let t := put w 12 (op.plus 0 41)
    if w 18 = t 12 then .tail (address (policy+464)) t else .tail (address (policy+265)) t
  invert : ∀ op w, runSegment code op 2 (policy+265) w =
    let t := put w 12 (op.plus 0 40)
    if w 18 ≠ t 12 then .tail (address (policy+476)) t else .tail (address (policy+267)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
