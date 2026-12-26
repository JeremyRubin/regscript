import RegScript.RV.BatchId
import RegScript.RV.Verifier.Code

namespace RegScript.RV64.Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def batchId : BatchId.Site := ⟨1915, 2234, 2034⟩

theorem batch_layout : BatchId.Layout code batchId := by
  constructor
  · intro op r; rfl
  · decide +kernel
  · intro r; rfl
  · intro op r; rfl
  · intro op r; rfl
  · intro r; rfl
  · intro r; rfl

end RegScript.RV64.Verifier
