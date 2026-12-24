import PolicyDataZero
import PolicyDataOrdinal
import PolicyDataRegisterSource
import WalkExecAssignValue
import WalkExecMoveEntry
import WalkExecBranchRegister
import WalkExecBranchRun

/-! The kind read preserves both the active loop ordinal and the
  register file, including the source of a self-copy. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b : UInt8} {bs : List UInt8}

open CSource.Charge
variable {caller : Registers} {bytes : List Nat} {site owner count workspace slots width : Nat}
  {origin size romSize operand source writer cell : Nat} {program : List UInt8} {work : Work}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {sel : UInt8}

open ReleaseBatch

variable {file : Register → Bytes}

theorem RegisterView.moveSource (regs : RegisterView v m workspace width file)
    (entry : DequeCaller domain v caller pc)
    (arena : ArenaSpace domain v workspace slots width)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (valid : sel.toNat < 15) (clean : ordinarySlot v m sel.toNat) :
    PolicyOp.Move.RegisterSource domain m (poolBase v) workspace width sel
      (file ⟨sel.toNat, valid⟩) := by
  let r : Register := ⟨sel.toNat, valid⟩
  have flag := regs.clean r clean
  have slot := regs.live r
  rw [flag] at slot
  have := entry.low
  have := CellWrite.residentBound (width := width) valid
  have fits : (file ⟨sel.toNat, valid⟩).length ≤ width := slot.fits
  refine ⟨valid, ?_, flag, slot.length, fits, ?_, ?_, slot.bytes⟩
  · unfold poolBase
    exact fun k lo hi => entry.stack k (by omega) (by omega)
  · unfold CellWrite.residentPtr
    omega
  intro k lo hi
  unfold CellWrite.residentPtr at lo hi
  exact arena.mapped k (by omega) (by unfold workspaceSize; omega)

def MoveResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (t : Registers)
    (start : Nat) (a : RAM) (len workspace width : Nat) (work : Work)
    (sel : UInt8) (bs xs : List UInt8) (ptr : Nat) :=
  if work.remaining.toNat < VM.units xs.length then
    PolicyOp.Answer text domain s t (start+538)
      (PolicyOp.Move.spanRAM t (PolicyOp.verifyRAM t len (sel::bs) a) ptr xs.length) false
  else ∃ u : Registers, u 2 = PolicyOp.base t ∧
    let z := PolicyOp.Move.charged t a len (sel::bs) work ptr xs.length
    let final := CellWrite.residentRAM (CellWrite.saved u z) workspace width (t 13) ptr xs.length
    Link.ThroughMoves text domain (PolicyOp.Move.Copied text domain t (start+538) final
      (workspace+2016+2*t 13) (CellWrite.residentPtr workspace width (t 13)) xs) s

theorem Instruction.moveValue {xs : Bytes}
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs b (0x15::sel::bs))
    (code : MoveCode text start byte policy)
    (linked : PolicyOp.Move.Linked text bytes policy operand source writer cell)
    (registers : SourceOp.RegisterCode (loadLinked text 0) source)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v (caller 11) program.length bytes.length workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (regs : CallRegisters v m workspace width file)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (head : cur.rest program = 0x15::sel::bs)
    (family : b.toNat / 16 = 11) (small : b.toNat % 16 < 15)
    (ordinary : ordinarySlot v m (b.toNat % 16))
    (clear : readLE m 2 (v 2+10056) = 0)
    (value : AssignValue width file (currentOrdinal v m) sel xs) :
    ∃ t a, WalkCaller domain v w t caller pc a site owner ∧
      PackedCall domain w t (site+214) (start+538) b 0x15 a ∧ VisitWrites v a m ∧
      ExecutionState domain v a (caller 11) program count 0x1b078 bytes work calls
        (cur.afterId program) fs ∧
      xs.length ≤ width ∧ ∃ ptr,
      MoveResult text domain s t start a cur.len workspace width work sel bs xs ptr := by
  obtain ⟨_, t, a, frame, call, writes, state, args, hit⟩ :=
    step.moveCall code entry space head family
  have stack := space.stack entry frame call
  have machine := call.verifyMachine entry frame state.budget
  have resident := space.resident entry frame call arena regs.fields writes
  have current : CallRegisters v a workspace width file :=
    regs.control arena entry (fun k sp cursor _ _ => writes k sp (by omega))
  have clean' : ordinarySlot v a sel.toNat := by
    have mask : readLE a 2 (v 2+10056) = readLE m 2 (v 2+10056) :=
      read_same _ _ fun k lo hi => writes k (by omega) (by omega)
    unfold ordinarySlot
    rw [mask]
    simp [clear]
  have safe : 0x1b078+bytes.length ≤ PolicyOp.base t ∨ t 2 ≤ 0x1b078 := by
    have := args.rom
    have := machine.above
    omega
  refine ⟨t, a, frame, call, writes, state, ?_⟩
  cases value with
  | literal lo hi =>
    refine ⟨arena.widthBound.1, 0x1b2bc + (sel.toNat-16), ?_⟩
    have result := linked.literal hit stack call.kind machine args.header args.above
      args.below args.wire args.input args.apart state.rom.toRodata args.rom
      lo hi resident (by rw [call.dst]; exact small) (by rw [call.dst]; exact ordinary)
    simp only [MoveResult, List.length_cons, List.length_nil, VM.units,
      show (0+1+7)/8 = 1 by decide, Nat.lt_one_iff]
    exact result
  | zero lo hi fits =>
    exact ⟨by simpa using fits, 0x1b2cc,
      linked.zero hit stack call.kind machine args.header args.above
        args.below args.wire args.input args.apart state.rom.toRodata args.rom lo hi
        resident (by rw [call.dst]; exact small) (by rw [call.dst]; exact ordinary) fits⟩
  | ordinal index active =>
    have currentId := (writes.before.ordinal entry).trans active
    unfold currentOrdinal at currentId
    split at currentId
    · contradiction
    rename_i running
    have ord := Option.some.inj currentId
    rw [← call.machine.trans step.call.machine] at running ord
    exact ⟨arena.widthBound.1, t 10+72,
      linked.ordinal hit stack call.kind machine args.header args.above
        args.below args.wire args.input args.apart state.rom.toRodata safe
        index running ord resident (by rw [call.dst]; exact small) (by rw [call.dst]; exact ordinary)⟩
  | register valid known _ =>
    subst xs
    have src := current.view.moveSource entry arena endPtr valid clean'
    exact ⟨src.fits, CellWrite.residentPtr workspace width sel.toNat,
      linked.register registers hit stack call.kind machine args.header args.above
        args.below args.wire args.input args.apart state.rom.toRodata safe
        resident (by rw [call.dst]; exact small) (by rw [call.dst]; exact ordinary) src⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
