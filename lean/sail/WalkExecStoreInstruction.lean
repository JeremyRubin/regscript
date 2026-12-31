import WalkExecStoreRegisters
import WalkExecStoreState
import WalkExecStoreWrites
import WalkExecMoveMeter
import WalkExecMoveRegister
import WalkExecCopyReplay
import WalkExecBranchRegister

/-! Resume the walker after a resident MOVE. Insufficient balance
  returns through cleanup before the cell copy is reached. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 32768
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

/-- Both register and bank sources resume at the same cell write. -/
theorem MoveResult.store {p : Nat} {xs : Bytes}
    (result : MoveResult text domain s t start a cur.len workspace width work sel bs xs p)
    (frame : WalkCaller domain v w t caller pc a site owner)
    (call : PackedCall domain w t (site+216) (start+532) b 0x15 a)
    (kind : VisitWrites v a m)
    (state : ExecutionState domain v a (caller 11) program count 0x1b4f0 bytes work calls
      (cur.afterId program) fs)
    (fits : xs.length ≤ width)
    (code : ControlCode text bytes 0x1b4f0 site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b4f0 bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (regs : CallRegisters v m workspace width file) (idle : Inactive v m ids)
    (small : b.toNat % 16 < 15)
    (ordinary : ordinarySlot v m (b.toNat % 16))
    (live : LiveFrames v m cur frames ids)
    (head : cur.rest program = 0x15::sel::bs) :
    if work.remaining.toNat < VM.units xs.length then FailedRange text domain s v caller pc m site owner
    else Link.ThroughMoves text domain (fun back => ∃ z,
      StoreWrites v workspace width z m ∧
      AtRange text domain back v caller pc site start owner program count 0x1b4f0 bytes
        ((cur.afterId program).afterId program) fs frames ids z (bodyCost work (VM.units xs.length)) calls ∧
      CallRegisters v z workspace width (copyFile file b xs) ∧ Inactive v z ids) s := by
  obtain ⟨writes, _, paid, spills, charged⟩ := call.meter frame entry space state head p xs.length
  simp only [MoveResult] at result
  split
  · rename_i empty
    rw [if_pos empty] at result
    have status := frame.packedPolicyStatus code.effect writes.spills result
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
  let z := PolicyOp.Move.charged t a cur.len (sel::bs) work p xs.length
  let out := CellWrite.residentRAM (CellWrite.saved u z) workspace width (b.toNat % 16) p xs.length
  have cellWrites : CellWrites v workspace width (b.toNat % 16) out z :=
    .resident space.room (by omega) fits
  have read : ReadStep v z m := fun k stack pos fee =>
    (paid k stack pos fee).trans (kind k (by omega) pos)
  have saved : WalkSpills v out a := fun k h =>
    (cellWrites.spills small space k h).trans (spills k h)
  have done := (cellWrites.toRegisters small).executed arena entry space apart charged
  obtain ⟨frames', idle'⟩ := (cellWrites.toRegisters small).live arena entry space
    (live.read (f := (cur.afterId program).afterId program) entry read rfl)
    (read.inactive entry idle)
  have old := regs.afterControl arena entry (depth := writerDepth) (by omega) read.range
  apply run.map
  intro back copied
  have status := frame.packedPolicyStatus code.effect saved copied.returned
  have loop := status.more code.driver.status code.driver.image
  refine ⟨out, (cellWrites.store small).trans read.range.store,
    ⟨loop.nested code.driver entry done deep, frames'⟩, ?_, idle'⟩
  exact cellWrites.registers small arena space entry old (read.ordinary entry ordinary)
    fits copied.length copied.bytes

theorem Instruction.store {xs : Bytes}
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b4f0 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : ControlCode text bytes 0x1b4f0 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (registers : SourceOp.RegisterCode (loadLinked text 0) source)
    (endPtr : workspace+(3080+15*width) < 2^64)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b4f0 bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (regs : CallRegisters v m workspace width file) (idle : Inactive v m ids)
    (family : b.toNat / 16 = 11) (small : b.toNat % 16 < 15)
    (ordinary : ordinarySlot v m (b.toNat % 16))
    (clear : readLE m 2 (v 2+10056) = 0) (value : AssignValue width file ids.head? sel xs)
    (live : LiveFrames v m cur frames ids)
    (head : cur.rest program = 0x15::sel::bs) :
    if work.remaining.toNat < VM.units xs.length then FailedRange text domain s v caller pc m site owner
    else Link.ThroughMoves text domain (fun back => ∃ z,
      StoreWrites v workspace width z m ∧
      AtRange text domain back v caller pc site start owner program count 0x1b4f0 bytes
        ((cur.afterId program).afterId program) fs frames ids z (bodyCost work (VM.units xs.length)) calls ∧
      CallRegisters v z workspace width (copyFile file b xs) ∧ Inactive v z ids) s := by
  rw [← live.ordinal idle] at value
  obtain ⟨t, a, frame, call, kind, state, fits, p, result⟩ := step.moveValue move linked
    registers entry space arena regs endPtr head family small ordinary clear value
  exact MoveResult.store result frame call kind state fits code entry space arena gap apart deep
    regs idle small ordinary live head

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
