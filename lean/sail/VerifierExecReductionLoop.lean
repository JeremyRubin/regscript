import ExecReductionLoopCode

/-! Each reduction mode is bound to its own linked entry point,
  two input byte loads and accumulator update. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem reduction_loop_code : BaseOp.ReductionLoop.Code code 3851 := by
  constructor
  · constructor
    · intro mode different w
      cases mode <;> first | contradiction | rfl
    · intro w; rfl
    · intro w; rfl
    · intro w; rfl
    · intro mode op w; cases mode <;> rfl
    · intro mode op w; cases mode <;> rfl
    · intro mode op w; cases mode <;> rfl
    intro mode w; cases mode <;> rfl
  · constructor <;> intro op w <;> rfl
  · intro square
    cases square <;> constructor <;> intro op w <;> rfl
  constructor <;> intro op w <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
