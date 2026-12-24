import WalkExecStoreRegisters
import WalkExecStoreState
import WalkExecStoreWrites
import WalkExecMoveMeter
import WalkExecMoveLiteral
import WalkExecAssignReplay
import WalkExecBranchRegister

/-! Resume the walker after a literal MOVE. Insufficient balance
  returns through cleanup before the cell copy is reached. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {l : Site}
  {byte operand source writer cell take reader : Nat}

theorem ReadStep.ordinary (same : ReadStep v a m) (entry : DequeCaller domain v caller pc)
    (ordinary : ordinarySlot v m index) : ordinarySlot v a index := by
  have := entry.machine
  have := entry.top
  have := entry.high
  unfold ordinarySlot
  rw [read_same 2 (v 2+10056) (other := m) (mem := a)
    (fun k lo hi => same k (by omega) (by omega) (by omega))]
  exact ordinary

theorem Instruction.store
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-768 ∨ v 2+22576 ≤ workspace)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b078 bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (regs : CallRegisters v m workspace width file) (idle : Inactive v m ids)
    (family : b.toNat / 16 = 11) (small : b.toNat % 16 < 15)
    (ordinary : ordinarySlot v m (b.toNat % 16))
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (live : LiveFrames v m cur frames ids)
    (head : cur.rest program = 0x15::sel::bs) :
    if work.remaining.toNat = 0 then FailedRange text domain s v caller pc m site owner
    else Link.ThroughMoves text domain (fun back => ∃ z,
      StoreWrites v workspace width z m ∧
      AtRange text domain back v caller pc site start owner program count 0x1b078 bytes
        ((cur.afterId program).afterId program) fs frames ids z (bodyCost work 1) calls ∧
      CallRegisters v z workspace width (assignFile file b sel) ∧ Inactive v z ids) s := by
  obtain ⟨t, a, frame, call, kind, state, _, _, result⟩ := step.moveLiteral move linked
    entry space arena regs.fields head family small ordinary lo hi
  obtain ⟨writes, _, paid, spills, charged⟩ := call.literalMeter frame entry space state head
  simp only [MoveResult] at result
  split
  · rename_i empty
    rw [if_pos empty] at result
    have status := frame.verifyStatus code.effect writes.spills result
    exact ⟨_, writes.range.trans kind.range,
      (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
        code.finish.status code.finish.exit code.finish.image⟩
  rename_i funded
  rw [if_neg funded] at result
  obtain ⟨u, sp, run⟩ := result
  have := frame.args.sp
  have := call.top
  have := space.room
  unfold PolicyOp.base at sp
  rw [call.dst] at run
  let p := 0x1b2bc + (sel.toNat-16)
  let z := PolicyOp.Move.charged t a cur.len (sel::bs) work p 1
  let out := CellWrite.residentRAM (CellWrite.saved u z) workspace width (b.toNat % 16) p 1
  have cellWrites : CellWrites v workspace width (b.toNat % 16) out z :=
    .resident space.room (by omega) arena.widthBound.1
  have read : ReadStep v z m := fun k stack pos fee =>
    (paid k stack pos fee).trans (kind k (by omega) pos)
  have saved : WalkSpills v out a := fun k h =>
    (cellWrites.spills small space k h).trans (spills k h)
  have done := cellWrites.executed small arena entry space apart charged
  obtain ⟨frames', idle'⟩ := cellWrites.live small arena entry space
    (live.read (f := (cur.afterId program).afterId program) entry read rfl)
    (read.inactive entry idle)
  have old := regs.afterControl arena entry (depth := 704) (by omega) read.range
  apply run.map
  intro back copied
  have status := frame.verifyStatus code.effect saved copied.returned
  have loop := status.more code.driver.status code.driver.image
  refine ⟨out, (cellWrites.store small).trans read.range.store,
    ⟨loop.nested code.driver entry done deep, frames'⟩, ?_, idle'⟩
  exact cellWrites.registers small arena space entry old (read.ordinary entry ordinary)
    arena.widthBound.1 copied.length copied.bytes

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
