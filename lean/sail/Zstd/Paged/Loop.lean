import Zstd.Paged.LoopDone
import Zstd.Paged.LoopStep

/-! Induct on the command count, including zero-bit transitions.
    The planner receives precisely the command list returned by the
    cursor model, and page delivery follows the logical byte prefix. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

private theorem extend {pages tail : List Delivery}
    {result : Option (Zstd.Bytes × Zstd.SeqState × List ZstdBounds.Sequence)}
    (size : made.size = out.size+cmd.step.literals+cmd.step.length)
    (remaining : rest.count = p.count-cmd.step.literals)
    (outside : Outside u o m a) (first : Route.Written o m a out.size cmd.step)
    (streamed : o.stream (Zstd.memory out) out.size ++ pages = o.stream (Zstd.memory made) made.size)
    (restored : Result domain u work o pc seed a made rest.count result s tail) :
    Result domain u work o pc seed m out p.count (result.map (prepend cmd.step)) s
      (pages ++ tail) := by
  obtain ⟨k,r,z,same,path,keep,reply⟩ := restored
  refine ⟨k,r,z,same,path,outside.trans keep,?_⟩
  cases result with
  | none => exact reply
  | some triple =>
    obtain ⟨final,st,steps⟩ := triple
    obtain ⟨status,bound,history,entropy,events,written⟩ := reply
    refine ⟨status,bound,history,entropy,?_,?_⟩
    · rw [← List.append_assoc,streamed]
      exact events
    intro on i valid
    change readLE z 2 (o.last+2 * i) =
      (Zstd.Native.locate out.size p.count (fun _ => []) (cmd.step::steps)).foldl
        (Zstd.Native.record i) (readLE m 2 (o.last+2 * i))
    rw [written on i valid,first on i valid,size,remaining,Zstd.Native.locate,List.foldl_cons]

theorem run {s : Cpu} {b : Registers} {m : RAM} {room k : Nat} {p : Pending}
    {out : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
    (route : Route.Runs) (drain : Drain.Runs) (h : Space domain u work o initial pc)
    (mem : Active domain u work o base seed m stream p out room recent)
    (regs : LoopRegs u b work room (Tables.project stream))
    (hit : Link.AtPC text domain s k (dest stream.count) b m) :
    ThroughPages domain o.visit o.arg
      (Result domain u work o pc seed m out p.count (decode o stream p out room recent)) s := by
  by_cases last : stream.count = 0
  · rw [dest,if_pos last] at hit
    exact finish drain h mem regs last hit
  rw [dest,if_neg last] at hit
  apply (advance route h mem regs (by omega) hit).bind
  rintro back pages (⟨bad,stopped⟩ | ⟨cmd,made,rest,fuel,r,a,eq,size,left,next,held,keep,mark,events,go⟩)
  · rw [bad]
    apply ThroughPages.done
    rw [List.append_nil]
    exact stopped
  rw [eq]
  apply (run route drain h next held go).map
  exact fun _ _ result => extend (cmd := cmd) (p := p) (rest := rest)
    size left keep mark events result
termination_by stream.count
decreasing_by
  change stream.count-1 < stream.count
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
