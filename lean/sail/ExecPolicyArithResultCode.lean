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
  if kind = 4 then 850 else if kind = 5 then 1035 else if kind = 6 then 1009 else 1052

structure Dispatch (code : List Insn) (policy : Nat) : Prop where
  split : ∀ w, runSegment code rv 2 (policy+846) w =
    let t := put w 11 5
    if rv.signedKey 5 < rv.signedKey (w 18) then .tail (address (policy+1007)) t
    else .tail (address (policy+848)) t
  numeric : ∀ w, runSegment code rv 2 (policy+848) w =
    let t := put w 11 4
    if w 18 ≠ 4 then .tail (address (policy+1035)) t else .tail (address (policy+850)) t
  predicate : ∀ w, runSegment code rv 2 (policy+1007) w =
    let t := put w 11 6
    if w 18 ≠ 6 then .tail (address (policy+1052)) t else .tail (address (policy+1009)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
