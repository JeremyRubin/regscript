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
  if kind = 4 then 947 else if kind = 5 then 1055 else if kind = 6 then 951 else 1072

structure Dispatch (code : List Insn) (policy : Nat) : Prop where
  split : ∀ w, runSegment code rv 2 (policy+943) w =
    let t := put w 11 5
    if rv.signedKey 5 < rv.signedKey (w 18) then .tail (address (policy+949)) t
    else .tail (address (policy+945)) t
  numeric : ∀ w, runSegment code rv 2 (policy+945) w =
    let t := put w 11 4
    if w 18 ≠ 4 then .tail (address (policy+1055)) t else .tail (address (policy+947)) t
  predicate : ∀ w, runSegment code rv 2 (policy+949) w =
    let t := put w 11 6
    if w 18 ≠ 6 then .tail (address (policy+1072)) t else .tail (address (policy+951)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
