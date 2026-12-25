import WalkExecAllMoveBankRead
import WalkExecStoreInstruction

/-! Copy a bank span into a resident register. The selector and price
  use the current bank snapshot and the current loop ordinal. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge ReleaseBatch Native.Execute

variable {domain : Nat → Prop} {s : Cpu} {v w caller : Registers} {m : RAM}
  {text bytes : List Nat} {pc site start byte policy owner count workspace width slots : Nat}
  {lengths storage operand source writer cell : Nat} {program bs xs : Bytes} {b sel : UInt8}
  {work : Work} {calls : UInt32} {cur : Suspended} {fs : List Suspended}
  {l : BatchId.Site} {take reader : Nat} {frames : List Saved} {ids : List Nat}
  {file : Register → Bytes} {banks : List ReleaseMachine.Bank}

theorem Instruction.bankStore
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : ControlCode text bytes 0x1b078 site start l policy take reader)
    (move : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (access : SourceOp.AccessCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length 0x1b078 bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (regs : CallRegisters v m workspace width file) (idle : Inactive v m ids)
    (family : b.toNat / 16 = 11) (small : b.toNat % 16 < 15)
    (ordinary : ordinarySlot v m (b.toNat % 16))
    (view : MoveBanks domain v m workspace width lengths storage banks)
    (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128) (fits : xs.length ≤ width)
    (value : SourceOp.bankValue banks ids.head? sel = some xs)
    (live : LiveFrames v m cur frames ids)
    (head : cur.rest program = 0x15::sel::bs) :
    if work.remaining.toNat < VM.units xs.length then FailedRange text domain s v caller pc m site owner
    else Link.ThroughMoves text domain (fun back => ∃ z,
      StoreWrites v workspace width z m ∧
      AtRange text domain back v caller pc site start owner program count 0x1b078 bytes
        ((cur.afterId program).afterId program) fs frames ids z (bodyCost work (VM.units xs.length)) calls ∧
      CallRegisters v z workspace width (copyFile file b xs) ∧ Inactive v z ids) s := by
  obtain ⟨_, t, a, frame, call, kind, state, args, hit⟩ :=
    step.moveCall move entry space head family
  have stack := space.stack entry frame call
  have machine := call.verifyMachine entry frame state.budget
  have resident := space.resident entry frame call arena regs.fields kind
  have := stack.top
  have := call.top
  have := step.args.sp
  have := call.reader.trans step.call.reader
  have := machine.above
  have := args.rom
  have := space.rom
  obtain ⟨_, u, invoked, next, fields⟩ := linked.move.enter linked.image hit stack call.kind machine
    args.header args.above args.below args.wire args.input args.apart state.rom.toRodata (by omega)
  have same := invoked.target.trans (call.machine.trans step.call.machine)
  have scratch : v 2-writerDepth ≤ u 12 ∧ u 12+16 ≤ v 2 := by rw [invoked.out]; omega
  have writes : PolicyRead v (PolicyOp.verifyRAM t cur.len (sel::bs) a) a :=
    fun i out pos => PolicyOp.verifyRAM.keep stack (by omega) (by omega)
  have updated : MoveBanks domain v (PolicyOp.verifyRAM t cur.len (sel::bs) a)
      workspace width lengths storage banks :=
    fun later => view (later.trans (writes.range.trans kind.range).store)
  have input := state.operandInputs entry linked.constants (by omega) writes same scratch
  rw [← live.ordinal idle, ← kind.before.ordinal entry] at value
  obtain ⟨p, back, bytes, clear, away, _⟩ := updated.read same scratch linked.select access
    linked.image next invoked.args input lo hi value
  have span := invoked.found linked.move.handler linked.move.entry.toLayout linked.image
    fields back bytes clear
  have result : MoveResult text domain s t start a cur.len workspace width work sel bs xs p := by
    unfold MoveResult
    split
    · rename_i short
      simpa only [PolicyOp.Move.AtSpan, short, ↓reduceIte] using span
    rename_i enough
    exact span.residentCopy linked.move.handler linked.move.entry.toLayout linked.store linked.image
      resident machine args.below (by rw [call.dst]; exact small) fits
      (by rw [call.dst]; exact ordinary) (by
        intro nonempty
        have := away nonempty
        unfold PolicyOp.base
        omega) (Nat.le_of_not_gt enough)
  exact MoveResult.store result frame call kind state fits code entry space arena gap apart deep
    regs idle small ordinary live head

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
