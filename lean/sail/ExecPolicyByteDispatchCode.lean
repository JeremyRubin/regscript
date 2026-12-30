import ExecPolicyByteState

/-! The dispatch debit pays for each byte operation. The handler
  loads the first length and selects the larger output width. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

structure DispatchCode (code : List Insn) (policy : Nat) : Prop where
  left : ∀ op w, runSegment code op 1 (policy+257) w =
    .read 8 (op.plus (w 2) 584) fun x => .tail (address (policy+258)) (put w 11 x)
  sizes : ∀ op w, runSegment code op 2 (policy+258) w =
    let t := put w 13 (op.plus (w 11) 0)
    if w 10 < w 11 then .tail (address (policy+261)) t else .tail (address (policy+260)) t
  right : ∀ op w, runSegment code op 1 (policy+260) w =
    .tail (address (policy+261)) (put w 13 (op.plus (w 10) 0))
  reverse : ∀ op w, runSegment code op 2 (policy+261) w =
    let t := put w 12 (op.plus 0 41)
    if w 18 = t 12 then .tail (address (policy+471)) t else .tail (address (policy+263)) t
  invert : ∀ op w, runSegment code op 2 (policy+263) w =
    let t := put w 12 (op.plus 0 40)
    if w 18 ≠ t 12 then .tail (address (policy+483)) t else .tail (address (policy+265)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
