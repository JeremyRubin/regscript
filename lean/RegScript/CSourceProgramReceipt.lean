import RegScript.CSourceProgramCoverage

namespace RegScript.CSource.ProgramReceipt
open Native VM Wire MixedReceipt

def engine (r : Resources σ) (ctx : Context) (program stream : Bytes) :=
  ProgramSimulation.engine (env r ctx program stream)
    (fun n => initial r program n.input n.remaining.toUInt32)

/-- Run the unbounded physical do/while with the same workspace across all
headers and frame transitions. Preflight and execution share the input bytes. -/
noncomputable def execute (r : Resources σ) (ctx : Context) (program : Bytes) (m : Resident) :
    Option Resident :=
  ExecutionProof.execute (engine r ctx program m.input) r.scratch ctx program m

private def simulation (r : Resources σ) (ctx : Context) (program stream : Bytes)
    (budget : UInt32) (scratch : Verify.Scratch) (resident : Dest.Resident r.layout r.memory)
    (size : program.length ≤ 4000000) (streamSize : stream.length ≤ 4000000)
    (faithful : ∀ site flag, (r.host ctx site flag).map Subtype.val = ctx.sighash site.toNat flag)
    (code : List Instr) (parsed : scan program = .program code) :
    ExecutionProof.Simulation (engine r ctx program stream) r.scratch ctx program
      (Verify.clearRegisters (scratch.start stream budget)) budget := by
  rw [Verify.clear_start]
  apply ProgramSimulation.simulation
  · simpa [Resident.initial] using
      start_ok r ctx program stream budget resident size streamSize
  · rw [Resident.initial_view]
    simpa [Resident.initial] using start_view r ctx program stream budget
  · exact size
  · exact ProgramSimulation.covered_of_scan parsed
  · exact faithful

theorem execute_eq (r : Resources σ) (ctx : Context) (program stream : Bytes)
    (budget : UInt32) (scratch : Verify.Scratch) (resident : Dest.Resident r.layout r.memory)
    (size : program.length ≤ 4000000) (streamSize : stream.length ≤ 4000000)
    (faithful : ∀ site flag, (r.host ctx site flag).map Subtype.val = ctx.sighash site.toNat flag)
    (code : List Instr) (parsed : scan program = .program code) :
    let m := Verify.clearRegisters (scratch.start stream budget)
    Option.Rel (fun t vm => t.Valid ctx budget ∧ t.view = vm) (execute r ctx program m)
      (execCode ctx (.start program code) code m.view) :=
  ExecutionProof.execute_eq _ _ _ _ _ _ code parsed size
    (simulation r ctx program stream budget scratch resident size streamSize faithful code parsed)

/-- The imported production loop has a finite execution for every program
that passed the scanner. Its result is independent of any fallback for
undefined reads and includes the physical workspace at normal completion. -/
theorem callsWalk (r : Resources σ) (ctx : Context) (program stream : Bytes)
    (budget : UInt32) (scratch : Verify.Scratch) (resident : Dest.Resident r.layout r.memory)
    (size : program.length ≤ 4000000) (streamSize : stream.length ≤ 4000000)
    (faithful : ∀ site flag, (r.host ctx site flag).map Subtype.val = ctx.sighash site.toNat flag)
    (code : List Instr) (parsed : scan program = .program code)
    (fallback : Step.State (MixedExec.State σ) → Driver.Status × Step.State (MixedExec.State σ)) :
    let m := Verify.clearRegisters (scratch.start stream budget)
    let vm := engine r ctx program stream
    ∃ tag t, Driver.CallsWalk (fun n => ScanPass.start program r.scratch (vm.install n)) (fun s =>
      (Step.call ⟨false, false⟩ (Step.withSourceRepeat (vm.header ctx program)) s).getD (fallback s)) m (tag,t) ∧
      (match execCode ctx (.start program code) code m.view with
       | none => tag = .invalid
       | some st => tag = .complete ∧ (vm.observe t.payload).Valid ctx budget ∧ (vm.observe t.payload).view = st) :=
  ExecutionProof.callsWalk _ _ _ _ _ _ code parsed size
    (simulation r ctx program stream budget scratch resident size streamSize faithful code parsed) fallback

/-- Public verifier with its physical execution driver and the transaction's
authenticated signature digests installed. -/
noncomputable def verifyInput (resources : Resources σ) (scratch : Verify.Scratch) (bits : Nat)
    (tx : Host.Tx) (idx : UInt32) (items : List Bytes) : Receipt :=
  let r := {resources with host := digest, abi := if bits = 32 then .word32 else .word64}
  Verify.run (VerifiedPasses.walks r.scratch (execute r)) scratch bits (fun _ => true)
    (Verify.transactionAuth tx idx) items true

/-- The source-linked verifier and the transaction specification return the
same public receipt for every transaction, input index and raw witness.
Byte lists provide backed input spans; the workspace is fully resident,
cleanup succeeds and the cryptographic callbacks use the transaction context. -/
theorem verifier_eq (resources : Resources σ) (scratch : Verify.Scratch) (bits : Nat)
    (abi : bits = 32 ∨ bits = 64) (resident : Dest.Resident resources.layout resources.memory) :
    verifyInput resources scratch bits =
      (fun tx idx items => Receipt.ofLeaf (Host.workBudget (Host.witnessSize items)) (Host.checkInput tx idx items)) := by
  let r : Resources σ := {resources with host := digest, abi := if bits = 32 then .word32 else .word64}
  funext tx idx items
  apply VerifiedPasses.checkInput_eq r.scratch (execute r) scratch bits abi _ tx idx items (by simp)
  intro e ctx admitted code parsed
  obtain ⟨same, cap⟩ := Verify.admitted admitted
  rw [same] at cap
  apply execute_eq r ctx e.program e.stream _ scratch resident (Nat.le_trans e.program_le_size cap)
    (Nat.le_trans (stream_le_size e) cap) _ code parsed
  intro site flag
  change (digest ctx site flag).map Subtype.val = _
  cases h : ctx.sighash site.toNat flag with
  | none => simp [digest, h]
  | some v => simp [digest, h, digest_size admitted h]

end RegScript.CSource.ProgramReceipt
