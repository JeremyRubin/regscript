import RegScript.CSource.Physical.ActiveNative
import RegScript.CSource.Public.Observation
import RegScript.ActiveBase
import RegScript.ExecutionActive
import RegScript.ExecutionVerifier
import RegScript.ScheduledActive

namespace RegScript.CSource.Public
open Extensions ReleasePublic PooledEntry ExecutionReads

/-- The source host checks scheduled reads one byte at a time before
letting the physical VM allocate a workspace. Resident items have no
read tape. Both paths use the original control block and annex. -/
noncomputable def activeBody (env : ReleaseVerifier.Environment) (ctx : TxGet.Context)
    (schedule : Option ByteArray) (host : ReleaseMachine.Host) : ReceiptBody := fun i entry => do
  if let some tape := schedule then
    let _ ← ExecutionReads.activeBody ctx host i.decoded i.stream entry.remaining.toNat
      (byteReader tape i.decoded.length) 0
  PhysicalBody.runNative ctx env.order env.workspace env.scratch host i.decoded i.stream entry

private theorem body_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (ctx : TxGet.Context) (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (i : Input) (entry : Receipt) (size : i.decoded.length ≤ 4000000) :
    activeBody env ctx schedule host i entry =
      (activeRun ctx schedule host i.decoded i.stream entry.remaining.toNat).map
        (ReleaseInterpreter.bodyReceipt entry) := by
  have native := PhysicalBody.runNative_eq ctx env.order env.workspace available env.scratch host
    i.decoded i.stream entry size
  unfold activeBody
  simp only [native]
  cases schedule with
  | none => rfl
  | some tape =>
    simp only [activeRun, ← Zstd.PageRead.span.eq_def, span_reader]
    cases h : ExecutionReads.activeBody ctx host i.decoded i.stream entry.remaining.toNat
        (byteReader tape i.decoded.length) 0 with
    | none => rfl
    | some r =>
      obtain ⟨s,f⟩ := r
      have ok := (activeBody_projects ctx host i.decoded i.stream entry.remaining.toNat).accept h
      rw [ok]
      rfl

theorem active_published (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (ctx : TxGet.Context) (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (items : List Bytes) (size : Nat) (ticks : UInt32) :
    published (activeBody env ctx schedule host) true items size ticks =
      ReleasePublic.pooled (activeRun ctx schedule) host (fun _ _ _ => true) true items size (some ticks) := by
  rw [published_eq]
  unfold pooledEntry ReleasePublic.pooled
  cases unpack items (some size) with
  | none => rfl
  | some i =>
    simp only [PooledEntry.pooled, PooledEntry.verifyInput]
    by_cases ok : i.admissible ticks = true
    · simp only [ReleasePublic.services, ReleaseInterpreter.bodyServices,
        funext (fun r => body_eq env available ctx schedule host i r (decoded_bounded ok))]
    · simp [ok,guard,failure,bind]

/-- Source observation for the resident raw or Zstd verifier. -/
noncomputable def activeResident (env : ReleaseVerifier.Environment)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32) :=
  ReleaseHost.withInput tx idx witness paths fun ctx =>
    ReleaseHost.presented Zstd.Native.resident
      (fun h w n => published (activeBody env ctx none h) true w n ticks) tx idx witness

theorem active_resident (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32) :
    activeResident env tx idx witness paths ticks =
      BaseMode.active ZstdHost.decode tx idx witness paths ticks := by
  simp only [activeResident, Zstd.Native.resident_eq, active_published env available]
  rfl

/-- The host may also select a scheduled item. Authenticate once
before selecting the read tape and its physical execution. -/
noncomputable def activeScheduled (env : ReleaseVerifier.Environment) (initial : FourHNative.Memory)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32) :=
  ReleaseHost.withInput tx idx witness paths fun ctx =>
    Scheduled.present (ZstdTransport.native initial)
      (fun schedule h w n t => published (activeBody env ctx schedule h) true w n t)
      tx idx witness ticks

theorem active_scheduled (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (initial : FourHNative.Memory) : activeScheduled env initial = Scheduled.active := by
  funext tx idx witness paths ticks
  simp only [activeScheduled, Scheduled.active, ZstdTransport.native_eq, ZstdTransport.decode_eq,
    active_published env available]

end RegScript.CSource.Public
