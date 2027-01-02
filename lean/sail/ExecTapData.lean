import ExecShaResume
import ExecTapCode
import RegScript.Extensions.TapPath

/-! The tagged continuation and order of the two borrowed descriptors determine the TapBranch parent. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}

open StreamingSha

def tag : Bytes := encode (taggedState "TapBranch")

structure Constants (domain : Nat → Prop) (m : RAM) : Prop where
  words : Sha.Constants domain m
  state : SourceOp.Borrow domain m 0x1c336 tag

theorem tag.size : tag.length = 40 := (tagged_size _).2

theorem Constants.keep (ro : Constants domain m) (same : ∀ j, j < 0x1c550 → a j = m j) :
    Constants domain a :=
  ⟨Sha.Update.constantsKeep ro.words (p := 0x1c550) (by decide) same,
    ro.state.keep (fun _ _ hi => same _ (by rw [tag.size] at hi; omega))⟩

def order (x y : Bytes) := if x < y then [x,y] else [y,x]

theorem order.size (x y : Bytes) : (order x y).length = 2 := by unfold order; split <;> rfl

theorem parent.size (x y : Bytes) : (TapPath.parent x y).length = 32 := by
  unfold TapPath.parent Host.tagged
  exact Hash.sha256_length _

theorem compute (left : xs.length = 32) (right : ys.length = 32) :
    Sha.result tag (order xs ys) true false = some (TapPath.parent xs ys) := by
  have ok : valid (taggedState "TapBranch") :=
    stateOf_valid _ (by simp)
  unfold Sha.result tag
  rw [decode_encode _ ok]
  by_cases h : xs < ys <;> simp [order,TapPath.parent,h,guard,tagged_eq,(tagged_size _).1,left,right]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
