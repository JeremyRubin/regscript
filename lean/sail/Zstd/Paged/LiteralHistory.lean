import Zstd.Paged.LiteralLoopHistory

/-! Each returned page is the corresponding slice of the logical
    stream, including prior data when the call starts within a page.
    The history includes every byte still in the physical buffer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


open Literal

variable {initial bytes : RAM} {J : Input} {failed : Failure}

theorem literalHistory (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (space : Region domain w o) (link : w 1 = address pc) (size : pos+w 13 ≤ o.size)
    (tape : w 2 ≤ o.start) (hist : o.History m initial bytes pos)
    (supply : Supply domain o w initial (o.stream bytes pos) J failed)
    (state : J pos (w 13) (Emit.saved w m) bytes) :
    ThroughPages domain o.visit o.arg
      (Result domain o w m pc (pos+w 13) (Tracked o initial (o.stream bytes pos) J) failed) s := by
  have := space.record
  have := space.buffer
  apply literalRun hit space link size (supply.strategy space)
  refine ⟨bytes,hist.same ?_ ?_ ?_,List.append_nil _,state⟩
  all_goals exact fun i l _ => space.stack.keep m i (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
