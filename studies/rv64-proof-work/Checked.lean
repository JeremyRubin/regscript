import Proposed
import RegScript.RVLeaves

namespace RegScript.RV64.Replay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem complete : pairs 0 code = proposed.map Transfer.pair := by decide +kernel
theorem targets : proposed.all Transfer.valid = true := by decide +kernel

theorem direct {t : Transfer} (member : t ∈ proposed) (r : Registers) :
    segment rv 2 t.pc r = .tail (address t.dest) (t.after r) :=
  transfer complete targets member r

theorem reader : embedded (load rsByteBytes 0) code site.reader = true := by decide +kernel

theorem layout : BatchId.Layout code site := by
  constructor
  · intro op r; rfl
  · decide +kernel
  · intro r; rfl
  · intro op r; rfl
  · intro op r; rfl
  · intro r; rfl
  · intro r; rfl

end RegScript.RV64.Replay
