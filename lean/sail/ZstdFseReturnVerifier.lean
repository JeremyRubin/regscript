import VerifierFetch

/-! The extra-bit failure and the return from build_fse both enter
    one instruction after the ordinary error branch. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem zstd_fse_result (op : Alu) (w : Registers) :
    runSegment code op 1 (9011+21) w =
      .tail (address (9011+22)) (put w 10 (op.plus (w 11) 0)) := by rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
