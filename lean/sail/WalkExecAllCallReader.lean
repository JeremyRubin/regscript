import WalkExecAllCallResume
import WalkExecBranchSlice

/-! Link a returned reader to the suffix left by the argument decoder.
    The saved length is the end of the caller's current control range,
    including a possible final BATCH terminator. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {m callerRAM : RAM} {s : Cpu} {work : Work} {calls : UInt32}
  {f : Suspended} {fs : List Suspended} {l : Site} {st : State}
  {lengths storage cursor slots p len pos n : Nat} {k : Scope} {bs rest : Bytes}
  {args : List Arg}

theorem argumentSuffix
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls f fs)
    (head : f.rest e.program = bs)
    (read : readArgs e.dir.cursorBanks.length n bs = some (args, rest)) (batch : Bool) :
    ({f.afterArgs rest with batch := batch} : Suspended).rest e.program = rest := by
  obtain ⟨small, cut⟩ := state.driver.suffix (body := rest)
    (by rw [head]; exact args_suffix _ _ _ _ _ read)
  change ((e.program.drop f.first).drop (0+(f.len-rest.length))).take
    (f.len-(f.len-rest.length)) = rest
  rwa [Nat.zero_add, Nat.sub_sub_self small]

private theorem returnedReader
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls f fs)
    (live : LiveFrames e.v m f k.saved k.ids)
    (base : f.first = e.dir.starts.1) (limit : f.len = pos+bs.length)
    (head : f.rest e.program = bs) :
    {f with batch := false} = k.reader e.dir pos bs := by
  have size := state.driver.unread
  rw [head] at size
  have := state.driver.bounds.1
  have position : f.pos = pos := by omega
  simp only [Scope.reader, base, limit, position, live.level]

theorem CalleeReturn.resumeMain (back : CalleeReturn e s m work calls f [])
    (ready : CallReady e lengths storage cursor callerRAM f k.saved k.ids st m)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (clear : readLE m 2 (e.v 2+10056) = 0) (root : k.inMain) (backed : k.backed e)
    (base : f.first = e.dir.starts.1) (limit : f.len = pos+bs.length)
    (head : f.rest e.program = if f.batch then 255::bs else bs) :
    e.live (invariant e (Cells e lengths storage)) k pos bs st s := by
  split at head
  · rename_i batch
    obtain ⟨z, writes, state, next, step⟩ := back.batchReady ready code entry space arena batch
    rw [head] at step
    have cleared : readLE z 2 (e.v 2+10056) = 0 :=
      (read_same _ _ (fun i lo hi => writes i (by omega) (by omega))).trans clear
    have tail := Suspended.rest_after head
    have reader := returnedReader state next.live base limit tail
    obtain ⟨boundary, cells⟩ := next.resumeMain step state code entry cleared root reader tail
    exact ⟨_, _, _, _, boundary, backed, cells⟩
  rename_i direct
  have reader := returnedReader back.state ready.live base limit head
  obtain ⟨boundary, cells⟩ := ready.resumeMain (back.direct (Bool.not_eq_true _ |>.mp direct))
    back.state code entry clear root reader head
  exact ⟨_, _, _, _, boundary, backed, cells⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
