import RegScript.CSource.Witness.Size
import RegScript.CSource.Public.Control

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open Public PooledEntry

def cleared (ticks : Option UInt32) (out : Option Receipt) : Frame :=
  {balance := ticks, output := out.map (fun _ => {}), clearedError := true}

/-- Initial stores occur even on rejection. As in the public wrapper
contract, the workspace, verifier, callback and witness array are
backed. A span's data pointer is checked separately inside the loop. -/
theorem guards (args : Parameters) (ticks : Option UInt32) (out : Option Receipt) :
    statements args {balance := ticks, output := out} program.guards =
      .done (if args.count = 3 ∨ args.count = 4 then .next (cleared ticks out)
        else .returned false (cleared ticks out)) := by
  obtain ⟨count,physical⟩ := args
  rcases count with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | n⟩⟩⟩⟩
  all_goals cases out <;> rfl

end RegScript.CSource.Witness
