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
  compute : ∀ op w, runSegment code op 14 (policy+304) w =
    .tail (address (policy+318)) (computed op w)
  maximum : ∀ w, runSegment code rv 1 (policy+318) w =
    if w 11 < w 10 then .tail (address (policy+943)) w
    else .tail (address (policy+319)) w
  select : ∀ op w, runSegment code op 1 (policy+319) w =
    .tail (address (policy+320)) (put w 10 (op.plus (w 11) 0))
  first : ∀ op w, runSegment code op 2 (policy+943) w =
    .read 4 (op.plus (w 8) 320) fun id =>
      let tag := op.signed 32 id
      if tag ≠ 0 then .tail (address (policy+322)) (put w 11 tag)
      else .tail (address (policy+945)) (put w 11 tag)
  second : ∀ op w, runSegment code op 2 (policy+320) w =
    .read 4 (op.plus (w 8) 320) fun id =>
      let tag := op.signed 32 id
      if tag = 0 then .tail (address (policy+945)) (put w 11 tag)
      else .tail (address (policy+322)) (put w 11 tag)
  zero : ∀ w, runSegment code rv 3 (policy+945) w =
    let t := put (put w 10 199) 12 1
    if w 11 = 1 then .tail (address (policy+324)) t else .tail (address (policy+948)) t
  other : ∀ w, runSegment code rv 2 (policy+322) w =
    if w 11 ≠ 1 then .tail (address (policy+948)) (put w 12 1)
    else .tail (address (policy+324)) (put w 12 1)
  one : ∀ op w, runSegment code op 2 (policy+324) w =
    .tail (address (policy+326)) (put (put w 10 4096) 10 (op.plus 4096 (2^64-1097)))
  balance : ∀ (one : Bool) op w,
    runSegment code op 2 (policy + if one then 326 else 948) w =
      .read 4 (op.plus (w 8) 20) fun left =>
        if left < w 10 then .tail (address (policy+875)) (put w 11 left)
        else .tail (address (policy + if one then 328 else 950)) (put w 11 left)
  funded : ∀ w, runSegment code rv 1 (policy+328) w = .tail (address (policy+950)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.SchnorrPrice
