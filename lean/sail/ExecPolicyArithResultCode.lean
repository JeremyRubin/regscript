import ExecPolicyEntry
import RegScript.ReleaseWords

/-! The four arithmetic and predicate kinds are selected by three
  compare-and-branch sites after both operands have been read. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Simple (kind : UInt8) : Prop :=
  kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7

def result (kind : UInt8) (x y : UInt64) : Bytes :=
  if kind = 4 then ReleaseWords.word (x.toNat + y.toNat)
  else if kind = 5 then ReleaseWords.word (x-y).toNat
  else if kind = 6 then ReleaseWords.predicate (x == y)
  else ReleaseWords.predicate (x < y)

def arm (kind : UInt8) :=
  if kind = 4 then 823 else if kind = 5 then 1014 else if kind = 6 then 999 else 1031

structure Dispatch (code : List Insn) (policy : Nat) : Prop where
  split : ∀ w, runSegment code rv 2 (policy+819) w =
    let t := put w 11 5
    if rv.signedKey 5 < rv.signedKey (w 18) then .tail (address (policy+997)) t
    else .tail (address (policy+821)) t
  numeric : ∀ w, runSegment code rv 2 (policy+821) w =
    let t := put w 11 4
    if w 18 ≠ 4 then .tail (address (policy+1014)) t else .tail (address (policy+823)) t
  predicate : ∀ w, runSegment code rv 2 (policy+997) w =
    let t := put w 11 6
    if w 18 ≠ 6 then .tail (address (policy+1031)) t else .tail (address (policy+999)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
