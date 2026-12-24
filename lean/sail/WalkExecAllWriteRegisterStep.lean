import WalkExecAllWriteRegister
import WalkExecAllConstantWriter

/-! Return a funded register write to the enclosing replay scope. The
  source may be an immediate program span or a linked constant. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {slots lengths storage writer pc cell p pos cost cursor : Nat}
  {s : Cpu} {w u : Registers} {m a z : RAM} {b : UInt8} {args rest xs : Bytes}
  {work : Work} {calls : UInt32} {st : State} {l : BatchId.Site} {policy take reader : Nat}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem Cells.readStep (data : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width) (read : ReadStep e.v m a) :
    Cells e lengths storage st m := by
  -- Only the register portion of the workspace needs to clear the reader stack.
  have span : workspaceSize 0 e.width ≤ workspaceSize slots e.width := by
    simp [workspaceSize]
  have regs : ArenaSpace e.domain e.v e.workspace 0 e.width := by
    have room := arena.room
    have away := arena.safe
    unfold OutsideDeque at away
    exact ⟨by decide, arena.widthBound, by omega,
      fun i lo hi => arena.mapped i lo (by omega), by unfold OutsideDeque; omega⟩
  have gap := space.cells
  apply data.stored entry space arena read.range.store _ rfl data.clean
  exact data.regs.afterControl regs entry (depth := writerDepth) (by simp [workspaceSize]; omega) read.range

theorem WriteCall.registerStep
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args ++ rest)
      st s a z work calls cursor w)
    (call : WriteCall e s u m writer pc (b.toNat%16) p xs)
    (read : ReadStep e.v m z)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes (bodyCost (Batch.unitCost work) cost) (calls+1)
      (k.reader e.dir (pos+1+args.length) rest) [])
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (source : xs.length ≠ 0 → (e.addr ≤ p ∧ p+xs.length ≤ e.addr+e.bytes.length) ∨
      (e.caller 11 ≤ p ∧ p+xs.length ≤ e.caller 11+e.program.length))
    (fits : xs.length ≤ 520) (enough : cost ≤ (dispatchState st).remaining)
    (returned : WriteReturn e u m pc)
    (image : Link.Image e.text) (store : PolicyOp.Move.Writer (loadLinked e.text 0) writer cell)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (address : e.addr = 0x1b078)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (width : e.width = 520) (small : b.toNat%16 < 15) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue {dispatchState st with remaining := (dispatchState st).remaining-cost} b xs)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have inputs : ReadStep e.v m a :=
    read.trans (fun i stack pos fee => paid.writes i (by omega) pos fee)
  have data := paid.data.2.readStep entry space arena inputs
  have outside (live : xs.length ≠ 0) : p+xs.length ≤ e.v 2-execStackDepth ∨ e.v 2 ≤ p := by
    have := space.wire
    have := space.rom
    have := source live
    omega
  have run := call.register image store entry space arena data sp outside small (by omega)
  rw [writeValue, if_neg (Nat.ne_of_lt small)]
  apply Link.ThroughMoves.map run
  rintro back ⟨r, result, writes, frame, regs⟩
  have status := returned result (writes.spills small space) frame
  have loop := status.more control.driver.status image
  rw [address] at apart state
  have next := writes.executed small arena entry space apart state
  have charge : bodyCost (Batch.unitCost work) cost = bodyCost work (1+cost) := bodyCost.add work 1 _
  rw [← address, charge] at next
  have walk := loop.nested control.driver entry next (by simp)
  have depth : (k.reader e.dir (pos+1+args.length) rest).depth =
      (k.reader e.dir pos (b::(args ++ rest))).depth := rfl
  obtain ⟨frames, idle⟩ := writes.live small arena entry space
    (paid.before.walk.2.read entry inputs depth) (inputs.inactive entry paid.before.idle)
  have head := Scope.readArgs (args := args) (rest := rest) (Scope.readByte paid.before.head).2
  have total : 1+cost ≤ st.remaining := by
    have := paid.funded
    have := paid.before.balance
    change cost ≤ st.remaining-1 at enough
    omega
  have live := paid.before.store paid.data entry space arena
    ((writes.store small).trans inputs.range.store) total ⟨walk, frames⟩ head regs idle
  simpa only [dispatchState, chargedState, Nat.sub_sub] using live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
