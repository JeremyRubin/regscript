import VerifierLeaf
import SourceCode

/-! Check selector dispatch and span stores at the linked rs_source entry. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem zeroPointer (w : Registers) :
    runSegment code rv 2 (3392+42) w =
      .tail (address (3392+44)) (put (put w 11 0x1c000) 11 0x1b8ac) := by
  have trace (op : Alu) : runSegment code op 2 (3392+42) w =
      .tail (address (3392+44)) (put (put w 11 0x1c000) 11 (op.plus 0x1c000 (2^64-1876))) := rfl
  rw [trace, show rv.plus 0x1c000 (2^64-1876) = 0x1b8ac by decide +kernel]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem source_code : SourceOp.Code code 3392 := by
  constructor <;> intros <;> first | exact zeroPointer _ | rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
