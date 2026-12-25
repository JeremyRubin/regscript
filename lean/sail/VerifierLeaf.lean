import VerifierFetch
import RegScript.RVImage
import RegScript.RVLeaves

/-! Check all four reader bodies against the text used by the CPU.
Branches within each body must agree after relocation. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem byte_leaf : Link.Leaf text 3216 rsByteBytes :=
  ⟨verifier_image, by decide +kernel⟩

theorem uleb_leaf : Link.Leaf text 3228 ulebBytes :=
  ⟨verifier_image, by decide +kernel⟩

theorem take_leaf : Link.Leaf text 3198 rsTakeBytes :=
  ⟨verifier_image, by decide +kernel⟩

theorem compact_leaf : Link.Leaf text 3285 rsCompactBytes :=
  ⟨verifier_image, by decide +kernel⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
