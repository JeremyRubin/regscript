import ExecPolicyVerifyCharge
import RegScript.Policy

/-! After checking the three operand lengths, the policy handler computes
  two variable fees and substitutes a fixed fee for either named domain. -/
namespace RegScript.RV64.SailProof.PolicyOp.SchnorrPrice

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def curveId : VM.Domain → Nat
  | .named i => i.val
  | .explicit _ _ => 4294967295

def computed (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.left (w 13) 3)) 12 (op.plus (w 13) 3)
  let t := put (put t 10 (op.plus (t 10) (w 11))) 11 (op.right (t 12) 2)
  let t := put t 12 (op.mask (t 12) (2^64-4))
  let t := put t 11 (op.mul (t 12) (t 11))
  let t := put t 12 (op.plus (w 13) 7)
  let t := put (put t 12 (op.right (t 12) 3)) 10 (op.plus (t 10) 4)
  let t := put t 12 (op.mul (t 12) (t 12))
  let t := put t 10 (op.mul (t 12) (t 10))
  let t := put t 11 (op.plus (t 11) 50)
  let t := put t 11 (op.mul (t 11) (w 13))
  put t 11 (op.plus (t 11) 199)

structure Code (code : List Insn) (policy : Nat) : Prop where
  compute : ∀ op w, runSegment code op 14 (policy+328) w =
    .tail (address (policy+342)) (computed op w)
  maximum : ∀ w, runSegment code rv 1 (policy+342) w =
    if w 11 < w 10 then .tail (address (policy+933)) w
    else .tail (address (policy+343)) w
  select : ∀ op w, runSegment code op 1 (policy+343) w =
    .tail (address (policy+344)) (put w 10 (op.plus (w 11) 0))
  first : ∀ op w, runSegment code op 2 (policy+933) w =
    .read 4 (op.plus (w 8) 320) fun id =>
      let tag := op.signed 32 id
      if tag ≠ 0 then .tail (address (policy+346)) (put w 11 tag)
      else .tail (address (policy+935)) (put w 11 tag)
  second : ∀ op w, runSegment code op 2 (policy+344) w =
    .read 4 (op.plus (w 8) 320) fun id =>
      let tag := op.signed 32 id
      if tag = 0 then .tail (address (policy+935)) (put w 11 tag)
      else .tail (address (policy+346)) (put w 11 tag)
  zero : ∀ w, runSegment code rv 3 (policy+935) w =
    let t := put (put w 10 199) 12 1
    if w 11 = 1 then .tail (address (policy+348)) t else .tail (address (policy+938)) t
  other : ∀ w, runSegment code rv 2 (policy+346) w =
    if w 11 ≠ 1 then .tail (address (policy+938)) (put w 12 1)
    else .tail (address (policy+348)) (put w 12 1)
  one : ∀ op w, runSegment code op 2 (policy+348) w =
    .tail (address (policy+350)) (put (put w 10 4096) 10 (op.plus 4096 (2^64-1097)))
  balance : ∀ (one : Bool) op w,
    runSegment code op 2 (policy + if one then 350 else 938) w =
      .read 4 (op.plus (w 8) 20) fun left =>
        if left < w 10 then .tail (address (policy+848)) (put w 11 left)
        else .tail (address (policy + if one then 352 else 940)) (put w 11 left)
  funded : ∀ w, runSegment code rv 1 (policy+352) w = .tail (address (policy+940)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.SchnorrPrice
