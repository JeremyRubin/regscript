import WalkExecAllFirstRun
import WalkExecAllCallReader

/-! Return to the original control range after a direct call or a
    RESTORE. A BATCH saves the same reader at the next record ID. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {k : Scope} {pos cursor lengths storage slots p len n mask : Nat}
  {b id : UInt8} {bs rest : Bytes} {s t : Cpu} {a z : RAM} {w : Registers}
  {work : Work} {calls : UInt32} {st result : State} {inv : DataInvariant}
  {args : List Arg} {l : Site}

theorem Paid.afterRecord
    (paid : Paid e inv k pos b (id::bs) st s a z work calls cursor w)
    (read : readArgs e.dir.cursorBanks.length n bs = some (args,rest)) :
    (afterRecordReader e k pos b bs rest).rest e.program = rest := by
  have tail : rest <:+ (k.reader e.dir pos (b::id::bs)).rest e.program := by
    rw [paid.before.head]
    exact (args_suffix _ _ _ _ _ read).trans
      ((List.suffix_cons id bs).trans (List.suffix_cons b _))
  obtain ⟨small, cut⟩ := paid.before.walk.1.2.driver.suffix tail
  change rest.length ≤ pos+(b::id::bs).length at small
  change ((e.program.drop e.dir.starts.1).drop (pos+(b::id::bs).length-rest.length)).take
    rest.length = rest at cut
  change ((e.program.drop e.dir.starts.1).drop (0+(pos+2+bs.length-rest.length))).take
    (pos+2+bs.length-(pos+2+bs.length-rest.length)) = rest
  rw [show pos+2+bs.length = pos+(b::id::bs).length by simp; omega, Nat.zero_add,
    Nat.sub_sub_self small]
  exact cut

theorem afterRecordLimit
    (read : readArgs e.dir.cursorBanks.length n bs = some (args,rest)) :
    (afterRecordReader e k pos b bs rest).len =
      pos+1+(id::bs).length-rest.length+rest.length := by
  have := (args_suffix _ _ _ _ _ read).length_le
  change pos+2+bs.length = _
  rw [List.length_cons]
  omega

theorem FirstReturned.direct
    (returned : FirstReturned e lengths storage k pos 0x5c id bs rest (dispatchState st) a
      (Batch.unitCost work) (calls+1) result t)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0x5c (id::bs) st s a z
      work calls cursor w)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (read : readArgs e.dir.cursorBanks.length n bs = some (args,rest)) :
    e.live (invariant e (Cells e lengths storage)) k (pos+1+(id::bs).length-rest.length)
      rest result t := by
  obtain ⟨m, before, _, _, _, _, _, _, _, done, depth, loop, state, ready⟩ := returned
  have back := CalleeReturn.run loop code entry state done depth
  have clear := recordRAM.clear entry before paid.data.2
    (show (0x5c : UInt8) ≠ 0x5e by decide) id (Batch.unitCost work) (calls+1)
  have regs := ready.saved.clobberReturn (f := afterRecordReader e k pos 0x5c bs rest)
    entry space clear ready.regs
  have current := ready.outerReturn entry space arena depth regs
  exact back.resumeMain current code entry space arena CalleeReturn.outerMasks.1
    paid.before.root paid.data.1 rfl (afterRecordLimit read) (paid.afterRecord read)

theorem FirstReturned.restore
    (returned : FirstReturned e lengths storage k pos 0x5e id bs rest (dispatchState st) a
      (Batch.unitCost work) (calls+1) result t)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0x5e (id::bs) st s a z
      work calls cursor w)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (read : readArgs e.dir.cursorBanks.length n bs = some (args,rest))
    (found : e.dir.returns[id.toNat]? = some mask) :
    e.live (invariant e (Cells e lengths storage)) k (pos+1+(id::bs).length-rest.length)
      rest {result with
        registers := fun r => if mask.testBit r.val then result.registers r
          else (dispatchState st).registers r} t := by
  obtain ⟨m, before, masks, input, _, _, _, _, _, done, depth, loop, state, ready⟩ := returned
  have back := CalleeReturn.run loop code entry state done depth
  have clean := recordRAM.clean entry before paid.data.2 0x5e id (Batch.unitCost work) (calls+1)
  have regs := ready.saved.restoreReturn (f := afterRecordReader e k pos 0x5e bs rest)
    entry space (masks rfl mask found) input clean ready.regs
  have current := ready.outerReturn entry space arena depth regs
  exact back.resumeMain current code entry space arena CalleeReturn.outerMasks.1
    paid.before.root paid.data.1 rfl (afterRecordLimit read) (paid.afterRecord read)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
