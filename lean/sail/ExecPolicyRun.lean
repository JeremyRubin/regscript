import ExecPolicyEntry

/-! Resolve a policy jump-table word from the linked read-only data. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

variable {domain : Nat → Prop} {m : RAM} {bytes : List Nat}
  {policy offset : Nat} {i : Fin 47}

theorem Target.ofData (rom : Link.Rodata domain 0x19800 bytes m)
    (within : 968 + 4 * i.val + 4 ≤ bytes.length)
    (word : readLE (Link.dataBytes bytes) 4 (968 + 4 * i.val) = address (policy+offset))
    (small : address (policy+offset) < 2^31) :
    Target domain m policy i offset := by
  have load := rom.load (offset := 968 + 4 * i.val) (n := 4) within
  rw [← Nat.add_assoc] at load
  exact ⟨load.1, load.2.trans word, small⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
