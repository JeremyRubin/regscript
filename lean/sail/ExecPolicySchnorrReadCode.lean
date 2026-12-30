import ExecPolicyPairMemory

/-! The three BIP340SCHNORR operands are read into distinct span
  descriptors. Their borrowed byte ranges may overlap each other. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

structure ReadCode (text bytes : List Nat) (addr policy operand : Nat) : Prop where
  target : ∀ {domain m}, Link.Rodata domain addr bytes m →
    Target domain m policy ⟨36, by decide⟩ 300
  key : Pair.Site (loadLinked text 0) policy operand (policy+300) 16
  signature : Pair.Site (loadLinked text 0) policy operand (policy+306) 576
  message : Pair.Site (loadLinked text 0) policy operand (policy+312) 560

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
