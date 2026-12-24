import RegScript.CSource.Batch.Destination
import RegScript.CSource.Batch.Execution
import RegScript.ReleaseControl.Admission

namespace RegScript.CSource.BatchScratch
open ReleaseControl

/-- The scan and replay select the same program-wide cursor and arity
tables, including for batches in routine bodies. -/
theorem replay_fits {d : Directory} {definition : Option Nat} {loops slots : Nat}
    {h : UInt8} {wire rest : Bytes} {b : ReleaseBatch.Batch}
    (read : frame d definition loops h wire = some (.special (.batch b) rest))
    (fits : d.cursorBanks.length ≤ slots) (named : BatchCursor.Named (arities d)) :
    b.banks = d.cursorBanks ∧ b.arities = arities d ∧
      b.banks.length ≤ slots ∧ BatchCursor.Named b.arities := by
  obtain ⟨sizes,banks,_⟩ := ReleaseBatch.read_records (batch_wire _ _ _ _ _ _ _ read)
  exact ⟨banks,sizes,by rw [banks]; exact fits,by rw [sizes]; exact named⟩

theorem scanned {d : Directory} {code : List Instr}
    (parsed : scan d none d.main = .code code) :
    scanBytes d none d.main.length ⟨0,0⟩ d.main = .complete := by
  have status := scanBytes_eq d none d.main.length ⟨0,0⟩ 0 d.main []
  change _ = (scan d none d.main).status at status
  rw [parsed] at status
  exact status

end RegScript.CSource.BatchScratch
