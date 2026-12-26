import InputReturn

namespace RegScript.RV64.SailProof.Input

def FrameWrites (base : Nat) (a m : RAM) :=
  ∀ k, (k < base ∨ base+464 ≤ k) → a k = m k

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
