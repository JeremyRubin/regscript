import RegScript.CSource.Batch.Transfer
import RegScript.CSource.Batch.Destination

namespace RegScript.CSource.BatchCursor
open ReleaseBatch (Effects)
open Physical (Machine Invocation)
variable {ctx : Invocation}

/-- The returned image combines the resulting bank and register contents
with the final cursor workspace. This applies after an arbitrary number
of nested calls, which can change both the banks and the cursors. -/
def snapshot (p : Machine ctx × Bytes) :=
  (p.1.overlay p.1.cursorMemory,p.1,p.2)

theorem replay_shared (e : Effects (Machine ctx)) (ops : CellServices e.move e.peek e.debit e.write)
    (arities banks wire : Bytes) (s : Machine ctx) (named : Named arities) :
    (replay e (transfer e banks) arities banks.length wire s).map snapshot =
      (ReleaseBatch.replay e arities banks wire s).map snapshot := by
  rw [replay_named e (transfer_eq e ops banks) named,replay_eq]

end RegScript.CSource.BatchCursor
