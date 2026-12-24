import WalkExecAllControl

/-! Main uses the current release registers and banks. The clear
  preservation mask keeps every register in its resident slot. -/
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
  clear : readLE a 2 (e.v 2+10056) = 0
  banks : MoveBanks e.domain e.v a e.workspace e.width lengths storage st.banks
  clean : st.code = []
  bounded : ∀ bank ∈ st.banks, ∀ xs ∈ bank.values, xs.length ≤ 520

private theorem initialWidth {bs : List ReleaseDirectory.Bank} {start size : Nat}
    (plan : ReleaseDirectory.Plan start bs size) :
    ∀ b ∈ bs, b.zeroValue.length ≤ 520 := by
  induction bs generalizing start with
  | nil => simp
  | cons b bs ih =>
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · unfold ReleaseDirectory.Bank.zeroValue
      split
      · simp
      rw [List.length_replicate]
      exact plan.2.1.2.1
    exact ih plan.2.2 x later

theorem Cells.initial (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (regs : CallRegisters e.v a e.workspace e.width (fun _ => []))
    (clear : readLE a 2 (e.v 2+10056) = 0)
    (banks : MoveBanks e.domain e.v a e.workspace e.width lengths storage (initialBanks e.dir.banks)) :
    Cells e lengths storage (e.initialState stream fee) a := by
  refine ⟨regs, clear, banks, rfl, ?_⟩
  have widths := initialWidth (ReleaseDirectory.parse_plan parsed)
  intro bank member xs live
  change bank ∈ initialBanks e.dir.banks at member
  cases decl : e.dir.banks with
  | nil => simp [decl, initialBanks] at member; subst bank; contradiction
  | cons b bs =>
    rw [decl] at member
    change bank ∈ (b::bs).map freshBank at member
    obtain ⟨desc, present, rfl⟩ := List.mem_map.mp member
    change xs ∈ List.replicate desc.count desc.zeroValue at live
    have eq := (List.mem_replicate.mp live).2
    rw [eq]
    exact widths desc (decl.symm ▸ present)

theorem Cells.stored (data : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (writes : StoreWrites e.v e.workspace e.width z a)
    (regs : CallRegisters e.v z e.workspace e.width next.registers)
    (banks : next.banks = st.banks) (clean : next.code = []) :
    Cells e lengths storage next z := by
  refine ⟨regs, writes.preserve entry space data.clear, ?_, clean, ?_⟩
  · rw [banks]
    exact fun later => data.banks (later.trans writes)
  rw [banks]
  exact data.bounded

theorem Cells.control (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-768 ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(4080+15*e.width) < 2^64)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    Control e (Cells e lengths storage) := by
  refine ⟨entry, ?_, ?_⟩
  · intro st a z cost ticks data writes _
    exact data.stored entry space writes.store
      (data.regs.afterControl arena entry (depth := 704) (by omega) writes) rfl data.clean
  intro st a data
  exact OperandReads.sources entry arena (by omega) endPtr data.regs
    (data.banks (RangeWrites.refl e.v a).store)

theorem Cells.resident (data : Cells e lengths storage st a) (r : Register) :
    (st.registers r).length ≤ e.width := by
  have clean := data.regs.view.clean r (by simp [ordinarySlot, data.clear])
  simpa [clean] using (data.regs.view.live r).fits

theorem Cells.sourceBound (data : Cells e lengths storage st a)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (ord : Option Nat) (sel : UInt8) (xs : Bytes)
    (hit : SourceOp.value st.registers st.banks ord sel = some xs) : xs.length ≤ 520 := by
  unfold SourceOp.value at hit
  split at hit
  · cases hit
    exact Nat.le_trans (data.resident _) arena.widthBound.2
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
