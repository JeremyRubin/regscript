import WalkExecAllControl
import WalkExecAllResume

/-! Close all three uncharged continuation rules against the linked
  walker. The data invariant and receipt survive each pop and rewind. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge Native.Execute

variable {e : Main} {k parent : Scope} {pos j cursor stop i : Nat} {wire tail body rest : Bytes}
  {s : Cpu} {a z : RAM} {work : Work} {calls : UInt32} {st : State}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader : Nat} {last sel : UInt8}

variable {data : Payload}
  (ctrl : Control e data)
  (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)

include ctrl code

theorem Control.join (le : pos ≤ stop)
    (live : e.live (invariant e data) (k.arm stop rest) pos [] st s) :
    Run (e.model (invariant e data) effects defs) s (some st)
      (e.live (invariant e data) k stop rest) := by
  obtain ⟨a, work, calls, cursor, before, safe, values⟩ := live
  obtain ⟨outer, suffix⟩ := safe
  obtain ⟨z, writes, walk, idle⟩ := k.join before.walk code ctrl.entry before.root le suffix.1
  exact .done (ctrl.resume before values writes walk before.root outer suffix (idle before.idle))

theorem Control.rewind (more : i < last.toNat)
    (live : e.live (invariant e data) (k.visit pos last body rest i) (pos+body.length) [] st s) :
    Run (e.model (invariant e data) effects defs) s (some st)
      (e.live (invariant e data) (k.visit pos last body rest (i+1)) pos body) := by
  obtain ⟨a, work, calls, cursor, before, safe, values⟩ := live
  have again := safe
  obtain ⟨_, _, span, positive, small⟩ := safe
  obtain ⟨z, writes, walk, idle⟩ := k.rewind before.walk code ctrl.entry before.root positive small more
  have suffix : e.suffix (k.visit pos last body rest (i+1)) pos body := ⟨span.1, span.2⟩
  exact .done (ctrl.resume before values writes walk before.root again suffix idle)

theorem Control.leave
    (live : e.live (invariant e data) (k.visit pos last body rest last.toNat)
      (pos+body.length) [] st s) :
    Run (e.model (invariant e data) effects defs) s (some st)
      (e.live (invariant e data) k (pos+body.length) rest) := by
  obtain ⟨a, work, calls, cursor, before, safe, values⟩ := live
  obtain ⟨outer, suffix, _, _, small⟩ := safe
  obtain ⟨z, writes, walk, idle⟩ := k.leave before.walk code ctrl.entry before.root small suffix.1
  exact .done (ctrl.resume before values writes walk before.root outer suffix idle)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
