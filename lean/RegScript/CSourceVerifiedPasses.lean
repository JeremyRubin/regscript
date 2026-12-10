import RegScript.CSourceScanPass
import RegScript.CSourceVerify

namespace RegScript.CSource.VerifiedPasses
open Native Host VM

abbrev ExecuteCall := Context → Bytes → Resident → Option Resident

def walks (scratch : Driver.Scratch) (execute : ExecuteCall) : Verify.Walks :=
  ⟨fun _ wire m => ScanPass.classify wire scratch m, execute⟩

private theorem admitted_size {items : List Bytes} {e : Envelope} {ctx : Context}
    {auth : Envelope → Option Context} (ok : admitEnvelope auth items = some (e, ctx)) :
    e.program.length ≤ 4000000 := by
  obtain ⟨rfl, cap⟩ := Verify.admitted ok
  exact Nat.le_trans e.program_le_size cap

/-- On a successful preflight, the C execution starts with empty registers.
Only states reached during that execution affect the public receipt. -/
def ExecutionAgrees (execute : ExecuteCall) (scratch : Verify.Scratch) (ctx : Context)
    (e : Envelope) (budget : UInt32) : Prop :=
  ∀ code, Wire.scan e.program = .program code →
    let m := Verify.clearRegisters (scratch.start e.stream budget)
    Option.Rel (fun t logical => t.Valid ctx budget ∧ t.view = logical)
      (execute ctx e.program m) (execCode ctx (.start e.program code) code m.view)

/-- Public receipt for an arbitrary transaction and witness. The actual
preflight pass discharges the scan obligation for every program. Only
execution on a fully decoded, admitted program remains to be supplied. -/
theorem checkInput_eq (scanScratch : Driver.Scratch) (execute : ExecuteCall)
    (scratch : Verify.Scratch) (bits : Nat) (abi : bits = 32 ∨ bits = 64)
    (dataPresent : Bytes → Bool) (tx : Tx) (idx : UInt32) (items : List Bytes)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true)
    (execution : ∀ e ctx, admitEnvelope (authenticate tx idx) items = some (e, ctx) →
      ExecutionAgrees execute scratch ctx e (workBudget32 (witnessSize items).toUInt32)) :
    Verify.run (walks scanScratch execute) scratch bits dataPresent
      (Verify.transactionAuth tx idx) items true =
      Receipt.ofLeaf (workBudget (witnessSize items)) (Host.checkInput tx idx items) := by
  apply Verify.checkInput_eq _ _ _ abi _ _ _ _ live
  intro e ctx admitted
  exact ⟨ScanPass.classify_eq e.program scanScratch _ (admitted_size admitted),
    execution e ctx admitted⟩

/-- When admission or preflight terminates validation, the full public
receipt is independent of every execution handler. This includes markers
inside either IF arm and malformed programs at any allowed depth. -/
theorem terminal_checkInput_eq (scanScratch : Driver.Scratch) (execute : ExecuteCall)
    (scratch : Verify.Scratch) (bits : Nat) (abi : bits = 32 ∨ bits = 64)
    (dataPresent : Bytes → Bool) (tx : Tx) (idx : UInt32) (items : List Bytes)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true)
    (terminal : ∀ e ctx, admitEnvelope (authenticate tx idx) items = some (e, ctx) →
      ∀ code, Wire.scan e.program ≠ .program code) :
    Verify.run (walks scanScratch execute) scratch bits dataPresent
      (Verify.transactionAuth tx idx) items true =
      Receipt.ofLeaf (workBudget (witnessSize items)) (Host.checkInput tx idx items) := by
  apply checkInput_eq _ _ _ _ abi _ _ _ _ live
  intro e ctx admitted code parsed
  exact False.elim (terminal e ctx admitted code parsed)

end RegScript.CSource.VerifiedPasses
