import WalkExecStoreInstruction

/-! Packed MOVE costs a dispatch and the fee for its source bytes.
  Either insufficient debit returns false before any copy. -/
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

def Suspended.afterAssign (cur : Suspended) (program : List UInt8) :=
  ((cur.afterId program).afterId program).afterId program

theorem Suspended.rest_assign (head : cur.rest program = b::0x15::sel::bs) :
    (cur.afterAssign program).rest program = bs :=
  rest_after (rest_after (rest_after head))

theorem AtRange.assign {xs : Bytes}
    (before : AtRange text domain s v caller pc site start owner program count 0x1b078 bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (registers : SourceOp.RegisterCode (loadLinked text 0) source)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b078 bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (regs : CallRegisters v m workspace width file) (idle : Inactive v m ids)
    (family : b.toNat / 16 = 11) (small : b.toNat % 16 < 15)
    (ordinary : ordinarySlot v m (b.toNat % 16))
    (clear : readLE m 2 (v 2+10056) = 0) (value : AssignValue width file ids.head? sel xs)
    (head : cur.rest program = b::0x15::sel::bs) :
    if work.remaining.toNat < 1+VM.units xs.length then FailedRange text domain s v caller pc m site owner
    else Link.ThroughMoves text domain (fun back => ∃ z,
      StoreWrites v workspace width z m ∧
      AtRange text domain back v caller pc site start owner program count 0x1b078 bytes
        (cur.afterAssign program) fs frames ids z (bodyCost work (1+VM.units xs.length)) (calls+1) ∧
      CallRegisters v z workspace width (copyFile file b xs) ∧ Inactive v z ids) s := by
  by_cases empty : work.remaining.toNat = 0
  · have size := before.1.2.driver.unread
    rw [head, List.length_cons] at size
    rw [if_pos (by omega)]
    exact before.1.depleted code.finish code.headers.cost entry (by omega) empty
  obtain ⟨_, a, step, paid, live⟩ :=
    before.1.paid code.headers entry before.2 head (movePending family (by unfold poolBase; omega)) empty
  have read : ReadStep v a m := fun k sp pos fee => paid k (by omega) pos fee
  have old := regs.afterControl arena entry (depth := writerDepth) (by omega) read.range
  have clear' : readLE a 2 (v 2+10056) = 0 := by
    have := entry.top
    have := entry.machine
    have := entry.high
    exact (read_same _ _ fun k lo hi => read k (by omega) (by omega) (by omega)).trans clear
  have run := step.store code move linked registers endPtr entry space arena gap apart deep old
    (read.inactive entry idle) family small (read.ordinary entry ordinary) clear' value live
    (Suspended.rest_after head)
  rw [unit_remaining empty] at run
  split
  · rw [if_pos (by omega)] at run
    exact run.prepend read.range
  rw [if_neg (by omega)] at run
  have charge : bodyCost (Batch.unitCost work) (VM.units xs.length) =
      bodyCost work (1+VM.units xs.length) := bodyCost.add work 1 _
  rw [charge] at run
  apply run.map
  rintro back ⟨z, same, done⟩
  exact ⟨z, same.trans read.range.store, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
