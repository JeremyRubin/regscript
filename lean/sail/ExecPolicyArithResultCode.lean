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
  if kind = 4 then 829 else if kind = 5 then 983 else if kind = 6 then 941 else 1000

structure Dispatch (code : List Insn) (policy : Nat) : Prop where
  split : ∀ w, runSegment code rv 2 (policy+825) w =
    let t := put w 11 5
    if rv.signedKey 5 < rv.signedKey (w 18) then .tail (address (policy+939)) t
    else .tail (address (policy+827)) t
  numeric : ∀ w, runSegment code rv 2 (policy+827) w =
    let t := put w 11 4
    if w 18 ≠ 4 then .tail (address (policy+983)) t else .tail (address (policy+829)) t
  predicate : ∀ w, runSegment code rv 2 (policy+939) w =
    let t := put w 11 6
    if w 18 ≠ 6 then .tail (address (policy+1000)) t else .tail (address (policy+941)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
