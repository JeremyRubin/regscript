import ExecPolicyPairMemory

/-! The three BIP340SCHNORR operands are read into distinct span
  descriptors. Their borrowed byte ranges may overlap each other. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

structure ReadCode (text bytes : List Nat) (addr policy operand : Nat) : Prop where
  target : ∀ {domain m}, Link.Rodata domain addr bytes m →
    Target domain m policy ⟨36, by decide⟩ 436
  key : Pair.Site (loadLinked text 0) policy operand (policy+436) 16
  signature : Pair.Site (loadLinked text 0) policy operand (policy+442) 560
  message : Pair.Site (loadLinked text 0) policy operand (policy+448) 544

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
