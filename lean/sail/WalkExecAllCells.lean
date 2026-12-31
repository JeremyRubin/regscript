import WalkExecAllArgSaved
import WalkExecPushBounds

/-! The same live register view serves main and routine bodies. The
  activation protects the caller's unmodified register bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch
open ReleaseInterpreter (initialBanks freshBank)
open Verifier

variable {e : Main} {lengths storage slots fee : Nat} {st next : State}
  {a z : RAM} {stream : Bytes}

structure Cells (e : Main) (lengths storage : Nat) (st : State) (a : RAM) : Prop where
  regs : CallRegisters e.v a e.workspace e.width st.registers
  «protected» : Protected e a
  banks : MoveBanks e.domain e.v a e.workspace e.width lengths storage st.banks
  clean : st.code = []
  fits : ∀ bank ∈ st.banks, ∀ xs ∈ bank.values, xs.length ≤ bank.shape.width
  rows : PushRows e.domain e.v a e.workspace lengths storage e.dir st.banks
  backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length e.addr
    e.bytes.length e.workspace e.width storage
  cursors : CursorRows e.v a e.workspace e.dir.cursorBanks st.ages

theorem Cells.bounded (data : Cells e lengths storage st a) :
    ∀ bank ∈ st.banks, ∀ xs ∈ bank.values, xs.length ≤ 520 :=
  data.rows.bounded data.fits

theorem Cells.initial
    (regs : CallRegisters e.v a e.workspace e.width (fun _ => []))
    (clear : Protected e a)
    (banks : MoveBanks e.domain e.v a e.workspace e.width lengths storage (initialBanks e.dir.banks))
    (rows : PushRows e.domain e.v a e.workspace lengths storage e.dir (initialBanks e.dir.banks))
    (cursors : CursorRows e.v a e.workspace e.dir.cursorBanks (List.replicate e.dir.cursorBanks.length 0))
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length e.addr
      e.bytes.length e.workspace e.width storage) :
    Cells e lengths storage (e.initialState stream fee) a := by
  refine ⟨regs, clear, banks, rfl, ?_, rows, backing, cursors⟩
  intro bank member xs live
  change bank ∈ initialBanks e.dir.banks at member
  cases decl : e.dir.banks with
  | nil => simp [decl, initialBanks] at member; subst bank; contradiction
  | cons b bs =>
    rw [decl] at member
    change bank ∈ (b::bs).map freshBank at member
    obtain ⟨desc, _, rfl⟩ := List.mem_map.mp member
    change xs ∈ List.replicate desc.count desc.zeroValue at live
    have eq := (List.mem_replicate.mp live).2
    rw [eq]
    change desc.zeroValue.length ≤ desc.width
    unfold ReleaseDirectory.Bank.zeroValue
    split <;> simp

theorem Cells.stored (data : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (change : RangeWrites e.v z a)
    (regs : CallRegisters e.v z e.workspace e.width next.registers)
    (banks : next.banks = st.banks) (ages : next.ages = st.ages) (clean : next.code = []) :
    Cells e lengths storage next z := by
  have saved : ArgSaved e z a := by
    have := space.cells
    have := entry.machine
    have := entry.top
    have := entry.high
    have machine := arena.safe.2
    unfold workspaceSize at machine
    exact .keep (fun i region => change i (by omega) (by omega) (by omega) (by omega))
  have writes : StoreWrites e.v e.workspace e.width z a := change.store
  refine ⟨regs, data.protected.trans saved, ?_, clean, ?_, ?_, data.backing, ?_⟩
  · rw [banks]
    exact fun later => data.banks (later.trans writes)
  · rw [banks]
    exact data.fits
  · rw [banks]
    exact data.rows.stored entry arena writes
  rw [ages]
  exact data.cursors.stored entry space arena writes

theorem Cells.control (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    Control e (Cells e lengths storage) := by
  have outside : e.workspace+workspaceSize slots e.width ≤ e.v 2-writerDepth ∨
      e.v 2+22576 ≤ e.workspace :=
    gap.imp_left (fun h => Nat.le_trans h (Nat.sub_le_sub_left
      (show writerDepth ≤ execStackDepth by decide) _))
  refine ⟨entry, ?_, ?_⟩
  · intro st a z cost ticks data writes _
    exact data.stored entry space arena writes
      (data.regs.afterControl arena entry (depth := writerDepth) outside writes) rfl rfl data.clean
  intro st a data
  exact OperandReads.sources entry arena outside endPtr data.regs
    (data.banks (RangeWrites.refl e.v a).store)

theorem Cells.sourceBound (data : Cells e lengths storage st a)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (ord : Option Nat) (sel : UInt8) (xs : Bytes)
    (hit : SourceOp.value st.registers st.banks ord sel = some xs) : xs.length ≤ 520 := by
  unfold SourceOp.value at hit
  split at hit
  · cases hit
    have fits := (data.regs.view.live ⟨sel.toNat, by assumption⟩).fits
    have := arena.widthBound.2
    split at fits <;> omega
  split at hit
  · simp only [SourceOp.bankValue, Option.bind_eq_some_iff] at hit
    obtain ⟨_, _, bank, found, cell⟩ := hit
    split at cell
    · exact data.bounded bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? cell)
    contradiction
  unfold SourceOp.immediateValue at hit
  split at hit
  · cases hit
    simp
  split at hit
  · cases hit
    rw [List.length_replicate]
    exact Nat.le_trans (RestrictedC.zeroLength_bound _) (by decide)
  split at hit
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hit
    simp
  contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
