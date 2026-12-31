import CheckSailStandalone

/-!
# Does the linked RV64 verifier return the model's result?

Sail companion to RegScript/Headline.lean. These return theorems
use the address-specific image at `ab2b8ee1`. For the current verifier,
see sail/VerifierFetch.lean and sail/README.md.

* Start with `rv64_model` for arbitrary serialized witnesses.
* Use `rv64_source` for the same comparison with the source verifier.
* Read `rv64_pooled` and `rv64_standalone` for the register and RAM equalities.

CheckSailRelease.lean defines ScheduledExecution and proves the pooled
results. CheckSailStandalone.lean covers the standalone entry.

Read `∀` as “for every”, `∃` as “there exists” and `∧` as “and”.
Between propositions, `P → Q` means “if P, then Q”. In a type like
`Nat → Prop`, the arrow describes a predicate on natural numbers.
-/

namespace RegScript.Headline
open RV64 RV64.SailProof
open Verifier WalkBatch.Preflight

/-! For every serialized witness, a failed host selection gives the zero
observation. Otherwise, given the public ABI, service table and storage
for reached allocations, there exists a Sail execution matching the
scheduled verifier. The second theorem uses the source model instead. -/

theorem rv64_model :
    ∀ (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32),
    ScheduledExecution ZstdTransport.decode tx idx witness ticks
      (Scheduled.verify tx idx witness ticks) := by
  exact scheduled_public

theorem rv64_source :
    ∀ (env : CSource.ReleaseVerifier.Environment) (initial : FourHNative.Memory)
      (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32),
    env.workspace.available →
    ScheduledExecution (ZstdTransport.native initial) tx idx witness ticks
      (Scheduled.source env initial tx idx witness ticks) := by
  intro env initial tx idx witness ticks
  intro available
  exact scheduled_source env available initial tx idx witness ticks

/-! At the pooled entry, compare the actual return register, balance in
RAM and optional receipt with the interpreter. The caller supplies the
entry conditions and backing for any allocation reached during the run.
The execution returns to the caller and preserves the required registers. -/

theorem rv64_pooled :
    ∀ (ports : Option ServicePCs) (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
      (base slots width : Nat) (refs : Input.Pointers) (e : PooledEntry.Input)
      (ticks : UInt32) (host : ReleaseMachine.Host) (ok : Bool) (owner : Nat),
    PooledPublic ports domain s r m base slots width refs e ticks host →
    (e.admissible ticks = true → ok = true →
      ∀ entry, PooledEntry.atEntry e.decoded.length ticks = some entry →
      ∀ dir, preflightDecision e.decoded ⟨entry.spent, entry.remaining⟩ = .inr dir →
      ∀ zero, backing dir slots width = .allocate zero →
        Input.Storage domain r base (r 10) slots width refs.wire e.decoded.length owner
          (storageBytes dir) ∧ BorrowedInputs (serviceCalls ports refs.user host) (r 11)
            refs.stream e.stream.length (storageBytes dir) owner) →
    let svc := ReleaseInterpreter.bodyServices ReleaseInterpreter.run host (fun _ _ _ => ok) true
    let expected := PooledEntry.pooled e ticks svc
    ∃ t regs a, Input.Execution domain refs.callback ok owner (serviceCalls ports refs.user host) s t ∧
      Ready t regs (BitVec.ofNat 64 (r 1)) ∧ Preserved r regs ∧
      regs 10 = expected.ok.toNat ∧ Covers t a domain ∧
      readLE a 4 (r 15) = expected.balance.toNat ∧
      (r 16 ≠ 0 → readReceipt a (r 16) = expected.result) := by
  intro ports domain s r m base slots width refs e ticks host ok owner
  intro run available
  exact PooledPublic.execute run ok owner available

/-! The standalone entry derives its budget from the program. For a
successfully unpacked witness, compare the return value and optional
receipt with the standalone source entry, including rejection. -/

open Standalone Input.Reservation in
theorem rv64_standalone :
    ∀ (domain : Nat → Prop) (s : Cpu) (m : RAM) (r : Registers) (base pc slots : Nat)
      (refs : Input.Pointers) (items : List Bytes) (e : PooledEntry.Input)
      (host : ReleaseMachine.Host) (auth : CSource.ReleasePublic.Auth) (services : ServicePCs)
      (owner : Nat),
    ABI domain s r m base pc slots 520 refs e →
    CSource.ReleasePublic.unpack items none = some e →
    Input.CallbackTable domain base (r 10) slots 520 (r 11)
      (initial m (standaloneArgs r)) (services.bindHost refs.user host) →
    (e.admissible 0 = true → auth e.decoded e.control e.annex = true →
      ∀ ticks, budget e.physical e.decoded = some ticks →
        Compute.entry e.decoded.length ≤ ticks.toNat →
        ∀ dir, preflightDecision e.decoded (Input.entryWork e.decoded.length ticks) = .inr dir →
          Storage (some (services.bindHost refs.user host)) domain r base slots 520 owner refs e dir) →
    let expected := CSource.ReleasePublic.standalone CSource.ReleasePublic.rawBudget
      ReleaseReplay.body host auth true items
    ∃ cpu t a, Input.Execution domain refs.callback (auth e.decoded e.control e.annex)
        owner (some (services.bindHost refs.user host)) s cpu ∧
      Ready cpu t (BitVec.ofNat 64 (r 1)) ∧ Preserved r t ∧
      t 10 = expected.2.toNat ∧ Covers cpu a domain ∧
      (r 14 ≠ 0 → readReceipt a (r 14) = expected.1) ∧ Imported host auth items r t a := by
  intro domain s m r base pc slots refs items e host auth services owner
  intro abi packed callbacks available
  exact Standalone.execute abi packed host auth services owner callbacks available

end RegScript.Headline
