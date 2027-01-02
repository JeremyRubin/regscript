import WalkExecAllMovePointer
import WalkExecAllMoveBankRead
import WalkExecAllCells

/-! Keep the selected pointer as well as the source bytes. A bank
  operand names a live slot in the original memory. All other
  operands live in register storage, the ordinal or constant data. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier SourceOp

variable {e : Main} {lengths storage slots : Nat} {st : State} {a z : RAM}
  {sel : UInt8} {xs : Bytes} {ord : Option Nat}

/-- The range below the policy frame remains available to the
    callee's spills. Empty sources need no address separation. -/
structure SourcePointer (e : Main) (a : RAM) (lengths storage : Nat)
    (st : State) (xs : Bytes) (p : Nat) : Prop where
  outside : xs.length ≠ 0 → p+xs.length ≤ e.v 2-execStackDepth ∨ e.v 2-752 ≤ p
  source : DirectPointer e.v e.workspace e.width p xs ∨
    BankPointer e.domain e.v a lengths storage st.banks p xs

def ReadsPointer (text : List Nat) (domain : Nat → Prop) (v : Registers) (m : RAM)
    (sel : UInt8) (xs : Bytes) (safe : Nat → Prop) :=
  ∀ {a t s fuel pc source}, RangeWrites v a m → t 10 = v 10 →
    v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ v 2 →
    SourceOp.Code (loadLinked text 0) source → SourceOp.AccessCode (loadLinked text 0) source →
    Link.Image text → Link.AtPC text domain s fuel source t a → SourceOp.Args t pc sel →
    SourceOp.Inputs domain t a (currentOrdinal v m) →
    ∃ p, Back text domain s t pc 1 (output t p xs.length a) ∧
      Borrow domain (output t p xs.length a) p xs ∧ MeterClear (t 10) p xs.length ∧ safe p

theorem Cells.resolve (cells : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (rom : 0x1c008 ≤ 0x1bca0+e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (endPtr : e.workspace+(3080+15*e.width) < 2^64)
    (before : RangeWrites e.v z a) (eq : currentOrdinal e.v z = ord)
    (value : SourceOp.value st.registers st.banks ord sel = some xs) :
    ReadsPointer e.text e.domain e.v z sel xs (SourcePointer e a lengths storage st xs) := by
  intro mem t s fuel pc source writes machine scratch common access image hit abi input
  rw [eq] at input
  have all := writes.trans before
  by_cases bank : 64 ≤ sel.toNat ∧ sel.toNat < 128
  · have view : MoveBanks e.domain e.v mem e.workspace e.width lengths storage st.banks :=
      fun later => cells.banks (later.trans all.store)
    unfold SourceOp.value at value
    rw [dif_neg (by omega), if_pos bank] at value
    obtain ⟨p, back, span, clear, away, ptr⟩ :=
      view.read machine scratch common access image hit abi input bank.1 bank.2 value
    exact ⟨p, back, span, clear, away, .inr (ptr.original cells.banks entry all)⟩
  have outside := gap.imp_left (fun h => Nat.le_trans h (Nat.sub_le_sub_left
    (show writerDepth ≤ execStackDepth by decide) _))
  have registers := cells.regs.afterControl (depth := writerDepth) arena entry outside all
  obtain ⟨p, back, span, clear, ptr⟩ :=
    registers.movePointer entry arena outside endPtr machine scratch common access
      image hit abi input bank value
  refine ⟨p, back, span, clear, ?_, .inl ptr⟩
  have := space.cells
  have := space.rom
  have := entry.top
  have := entry.high
  have := entry.machine
  unfold DirectPointer at ptr
  intro _
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
