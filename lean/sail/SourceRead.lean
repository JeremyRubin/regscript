import SourceRegisterView
import SourceBankRead

/-! One specification for all 256 selectors at rs_source entry.
  The release operation leaves the abstract state unchanged. A successful
  concrete return writes a span that remains readable in the resulting RAM. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
open WalkBatch WalkBatch.Preflight ReleaseBatch
variable {caller : Registers} {back slots : Nat} {file : Register → Bytes} {flag : Bool}
variable {ord : Option Nat} {st : ReleaseMachine.State} {banks : List ReleaseMachine.Bank}
  {lengths storage : Nat}

def value (file : Register → Bytes) (banks : List ReleaseMachine.Bank) (ord : Option Nat)
    (sel : UInt8) : Option Bytes :=
  if reg : sel.toNat < 15 then some (file ⟨sel.toNat, reg⟩)
  else if 64 ≤ sel.toNat ∧ sel.toNat < 128 then bankValue banks ord sel
  else immediateValue ord sel

theorem value.release (st : ReleaseMachine.State) (ord : Option Nat) (sel : UInt8) :
    ReleaseMachine.source ord sel st =
      (value st.registers st.banks ord sel).map fun xs => (xs, st) := by
  unfold value
  split
  · rename_i small
    simp [ReleaseMachine.source, small]
    rfl
  split
  · rename_i bank
    exact bankValue.release bank.1 bank.2
  rename_i other
  exact Immediate.release ⟨by omega, other⟩ ord st

structure AccessCode (code : List Insn) (source : Nat) : Prop where
  registers : RegisterCode code source
  banks : BankCode code source
  slots : SlotCode code source

theorem Code.read (code : Code (loadLinked text 0) source)
    (access : AccessCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel source t m)
    (abi : Args t pc sel) (data : Inputs domain t m ord)
    (entry : DequeCaller domain v caller back)
    (arena : ArenaSpace domain v workspace slots width) (regs : CallRegisters v m workspace width file)
    (memory : Banks domain m t pool lengths storage banks)
    (machine : t 10 = v 10) (scratch : t 12+16 ≤ v 2 ∧
      (t 12+16 ≤ workspace ∨ workspace+workspaceSize slots width ≤ t 12))
    (endPtr : workspace+(3080+15*width) < 2^64) :
    Reads text domain s t pc m (value file banks ord sel) := by
  unfold value
  split
  · rename_i small
    exact access.registers.read code image hit abi small entry arena regs machine scratch endPtr
  split
  · rename_i bank
    exact access.banks.read code access.slots image hit abi data memory bank.1 bank.2
  rename_i other
  exact code.immediate image hit abi data ⟨by omega, other⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
