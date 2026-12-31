import CheckSailStandalone

/-!
# Does the linked RV64 verifier return the model's result?

The linked verifier uses the active frame reader and transaction
context. The caller provides the authenticated paths for indexed
operations. See sail/VerifierFetch.lean for the image correspondence.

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
    ∀ (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
      (paths : ReleaseHost.Paths tx) (ticks : UInt32),
    ScheduledExecution ZstdTransport.decode tx idx witness paths ticks
      (Scheduled.active tx idx witness paths ticks) := by
  exact scheduled_public

theorem rv64_source :
    ∀ (env : CSource.ReleaseVerifier.Environment) (initial : FourHNative.Memory)
      (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
      (paths : ReleaseHost.Paths tx) (ticks : UInt32),
    env.workspace.available →
    ScheduledExecution (ZstdTransport.native initial) tx idx witness paths ticks
      (CSource.Public.activeScheduled env initial tx idx witness paths ticks) := by
  intro env initial tx idx witness paths ticks
  intro available
  exact scheduled_source env available initial tx idx witness paths ticks

/-! At the pooled entry, compare the actual return register, balance in
RAM and optional receipt with the interpreter. The caller supplies the
entry conditions and backing for any allocation reached during the run.
The execution returns to the caller and preserves the required registers. -/

theorem rv64_pooled :
    ∀ (ports : ServicePCs) (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
      (base slots : Nat) (refs : Input.Pointers) (e : PooledEntry.Input)
      (ticks : UInt32) (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (ok : Bool) (owner : Nat),
    PooledABI (some ports) domain s r m base slots 520 refs e ticks ctx host →
    (e.admissible ticks = true → ok = true →
      ∀ entry, PooledEntry.atEntry e.decoded.length ticks = some entry →
      ∀ dir, preflightDecision e.decoded ⟨entry.spent, entry.remaining⟩ = .inr dir →
      ∀ zero, backing dir slots 520 = .allocate zero →
        Input.Storage domain r base (r 10) slots 520 refs.wire e.decoded.length owner
          (storageBytes dir) ∧ BorrowedInputs (some ports) (serviceCalls (some ports) refs.user ctx host) (r 11)
            refs.stream e.stream.length (storageBytes dir) owner) →
    let svc := ReleaseInterpreter.bodyServices (Extensions.run ctx) host (fun _ _ _ => ok) true
    let expected := PooledEntry.pooled e ticks svc
    ∃ t regs a, Input.Execution domain refs.callback ok owner (serviceCalls (some ports) refs.user ctx host) s t ∧
      Ready t regs (BitVec.ofNat 64 (r 1)) ∧ Preserved r regs ∧
      regs 10 = expected.ok.toNat ∧ Covers t a domain ∧
      readLE a 4 (r 15) = expected.balance.toNat ∧
      (r 16 ≠ 0 → readReceipt a (r 16) = expected.result) := by
  intro ports domain s r m base slots refs e ticks ctx host ok owner
  intro abi available
  exact (pooled_public abi (fun _ _ => SupportedMain.ofServices)).execute ok owner available

/-! The standalone entry derives its budget from the program. For a
successfully unpacked witness, compare the return value and optional
receipt with the active interpreter and the imported standalone C
wrapper, including rejection. -/

open Standalone Input.Reservation in
theorem rv64_standalone :
    ∀ (domain : Nat → Prop) (s : Cpu) (m : RAM) (r : Registers) (base pc slots : Nat)
      (refs : Input.Pointers) (items : List Bytes) (e : PooledEntry.Input)
      (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
      (auth : CSource.ReleasePublic.Auth) (services : ServicePCs) (owner : Nat),
    ABI domain s r m base pc slots 520 refs e →
    CSource.ReleasePublic.unpack items none = some e →
    Input.ServiceInput domain base (r 10) slots 520 (r 11)
      (initial m (standaloneArgs r)) (services.bindHost ctx refs.user host) services.valueAt →
    (e.admissible 0 = true → auth e.decoded e.control e.annex = true →
      ∀ ticks, budget e.physical e.decoded = some ticks →
        Compute.entry e.decoded.length ≤ ticks.toNat →
        ∀ dir, preflightDecision e.decoded (Input.entryWork e.decoded.length ticks) = .inr dir →
          Storage (some services) (some (services.bindHost ctx refs.user host))
            domain r base slots 520 owner refs e dir) →
    let expected := CSource.ReleasePublic.standalone CSource.ReleasePublic.rawBudget
      (Extensions.run ctx) host auth true items
    ∃ cpu t a, Input.Execution domain refs.callback (auth e.decoded e.control e.annex)
        owner (some (services.bindHost ctx refs.user host)) s cpu ∧
      Ready cpu t (BitVec.ofNat 64 (r 1)) ∧ Preserved r t ∧
      t 10 = expected.2.toNat ∧ Covers cpu a domain ∧
      (r 14 ≠ 0 → readReceipt a (r 14) = expected.1) ∧ Imported ctx host auth items r t a := by
  intro domain s m r base pc slots refs items e ctx host auth services owner
  intro abi packed callbacks available
  exact Standalone.execute abi packed ctx host auth services owner callbacks available

run_cmd auditExecution (allowPlatform := true)

end RegScript.Headline
