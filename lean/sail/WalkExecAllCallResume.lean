import WalkExecAllCallReturnRegisters

/-! Preserve the complete replay state through a return. Outermost
    returns start a fresh preservation interval. Nested returns keep
    the saved caller slots inherited from the outer routine. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {a m callerRAM : RAM} {s : Cpu} {work : Work} {calls : UInt32}
  {cur f : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat} {l : Site}
  {st : State} {result : Register → Bytes} {lengths storage cursor slots p len pos : Nat}
  {k : Scope} {bs : Bytes}

theorem CallReady.nestedReturn
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (nested : fs ≠ []) (depth : cur.depth = f.depth) :
    CallReady e lengths storage cursor callerRAM f frames ids st
      (returnRAM e.v a fs.length (e.caller 11) f) :=
  ready.driver entry space arena (.driver .pop) depth.symm
    (fun i lo hi => returnRAM.keep (by omega) (.inl (by simpa using nested)) (by omega))

theorem CallReady.outerReturn
    (ready : CallReady e lengths storage cursor callerRAM cur frames ids st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (depth : cur.depth = f.depth)
    (regs : CallRegisters e.v (returnRAM e.v a 0 (e.caller 11) f) e.workspace e.width result) :
    let z := returnRAM e.v a 0 (e.caller 11) f
    CallReady e lengths storage cursor z f frames ids {st with registers := result} z := by
  have same : CallWrites e.v (returnRAM e.v a 0 (e.caller 11) f) a := .driver .pop
  have banks := ready.banks.driver entry space arena same
  have words := ready.words.keep (fun i lo hi => same.machine entry i (by omega) (by omega))
  exact ⟨regs, ⟨banks.banks, banks.rows, banks.backing, banks.fits, banks.cursors⟩, .refl,
    same.frames entry ready.live depth.symm, same.idle entry ready.idle, ready.remaining,
    ready.stream.keep (fun i lo hi => same.machine entry i (by omega) (by omega)),
    same.caller ready.kept, same.metadata entry ready.metadata,
    ⟨words.spent, words.remaining, words.dispatched, words.hashCalls, words.hashBlocks⟩,
    ready.bound, ready.clean⟩

/-- The batch bit is only read from a suspended ReturnFrame. It has no
    effect on the reader after the optional continuation ID is consumed. -/
theorem CallReady.resume
    (ready : CallReady e lengths storage cursor callerRAM f (k.saved e.activation) k.ids st m)
    (loop : AtLoop e.text e.domain s e.v e.caller e.pc m e.site e.owner)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls f e.activation.stack)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (caller : Protected e callerRAM) (root : k.aligned e.activation)
    (reader : {f with batch := false} = k.reader e.activation e.dir pos bs)
    (head : f.rest e.program = bs) :
    Boundary e k pos bs st s m work calls cursor ∧ Cells e lengths storage st m := by
  have reset : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls {f with batch := false} e.activation.stack := by
    have d := state.driver
    exact ⟨⟨d.data, d.stack, ⟨d.current.pointer, d.current.length, d.current.position⟩,
      d.depth, d.bounds, d.valid⟩, state.budget, state.rom, state.outside⟩
  have live := ready.live
  have frames : LiveFrames e.v m {f with batch := false} (k.saved e.activation) k.ids :=
    ⟨live.level, live.stack, live.definition, live.count, live.limited, live.branches, live.active⟩
  have rest : ({f with batch := false} : Suspended).rest e.program = bs := head
  rw [reader] at reset frames rest
  have banks := ready.banks
  exact ⟨⟨⟨loop.cursor code entry reset, frames⟩, root, ready.bound, rest, ready.idle,
    ready.stream, ready.remaining, ready.words, ready.kept, ready.metadata⟩,
    ready.regs, caller.trans ready.saved, banks.banks, ready.clean, banks.fits, banks.rows, banks.backing, banks.cursors⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
