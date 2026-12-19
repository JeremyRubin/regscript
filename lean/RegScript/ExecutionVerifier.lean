import RegScript.ExecutionBody
import RegScript.ZstdPageReadPhysical
import RegScript.CSourceReleaseAccounting

/-! The resident C verifier receives decoded bytes. For a scheduled
leaf the host additionally checks the logical execution reads. The
executable path computes the receipt and reads in one replay. -/
namespace RegScript.ExecutionReads
open PooledEntry CSource
open Zstd.PageRead

/-- Reference rule, one logical read for each byte of each field. -/
def byteReader (tape : ByteArray) (size : Nat) : Reader :=
  fun f pos len => check tape size f ((List.range len).map (pos + ·))

theorem span_reader (tape : ByteArray) (size : Nat) :
    span tape size = byteReader tape size :=
  funext fun f => funext fun pos => funext fun len => span_eq tape size f pos len

/-- Raw and resident items have no execution schedule, irrespective
of the size or the first byte of the authenticated program. -/
def run (schedule : Option ByteArray) : ReleasePublic.Body := fun host program stream remaining =>
  match schedule with
  | none => ReleaseInterpreter.run host program stream remaining
  | some tape =>
    -- Capture the array itself. Partial application of span lets the compiler
    -- defer building the table until each read.
    let size := program.length
    let expiry := expiryTable tape size
    (body (spanWith expiry size) host program stream remaining 0).map Prod.fst

theorem run_success (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (program stream : List UInt8) (remaining : Nat) (s : ReleaseMachine.State)
    (ok : run schedule host program stream remaining = some s) :
    ReleaseInterpreter.run host program stream remaining = some s := by
  cases schedule with
  | none => exact ok
  | some tape =>
    rw [run] at ok
    obtain ⟨⟨_,f⟩, accepted, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact (body_projects (fail := True) (watch := span tape program.length)
      (fun _ _ _ _ => trivial) host program stream remaining).accept accepted

/-- With page constraints disabled, replay agrees on failures too. -/
theorem unrestricted (host : ReleaseMachine.Host) (program stream : List UInt8) (remaining f : Nat) :
    (body (fun cursor _ _ => some cursor) host program stream remaining f).map Prod.fst =
      ReleaseInterpreter.run host program stream remaining :=
  (body_projects (fail := False) (watch := fun cursor _ _ => some cursor)
    (by intro _ _ _ h; contradiction) _ _ _ _).erase f

/-- The host publishes a physical receipt only after the execution
read condition passes. The executable path fuses the two
obligations into one traversal. -/
noncomputable def guarded (env : ReleaseVerifier.Environment) (host : ReleaseMachine.Host)
    (schedule : Option ByteArray) : ReleasePublic.ReceiptBody := fun input entry => do
  if let some tape := schedule then
    discard <| body (byteReader tape input.decoded.length) host input.decoded input.stream
      entry.remaining.toNat 0
  ReleaseVerifier.body env host input entry

private theorem guarded_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (host : ReleaseMachine.Host) (schedule : Option ByteArray) (input : Input)
    (size : input.decoded.length ≤ 4000000) (entry : Receipt) :
    guarded env host schedule input entry =
      (run schedule host input.decoded input.stream entry.remaining.toNat).map
        (ReleaseInterpreter.bodyReceipt entry) := by
  cases schedule with
  | none => exact ReleaseVerifier.body_eq env available host _ _ size
  | some tape =>
    simp only [guarded, run, ← span.eq_def, span_reader, bind,
      ReleaseVerifier.body_eq env available host _ _ size]
    cases h : body (byteReader tape input.decoded.length) host input.decoded input.stream
        entry.remaining.toNat 0 with
    | none => rfl
    | some r =>
      obtain ⟨s,f⟩ := r
      have ok := (body_projects (fail := True) (watch := byteReader tape input.decoded.length)
        (fun _ _ _ _ => trivial) host input.decoded input.stream entry.remaining.toNat).accept h
      rw [ok]
      rfl

def pooled (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (items : List (List UInt8)) (transmitted : Nat) (ticks : UInt32) : Observation :=
  ReleasePublic.pooled (run schedule) host (fun _ _ _ => true) true items transmitted (some ticks)

/-- Independent host check plus the source-linked receipt, compared
with the integrated interpreter on malformed and accepted inputs. -/
theorem pooled_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (items : List (List UInt8)) (transmitted : Nat) (ticks : UInt32) :
    ReleasePublic.pooledEntry (guarded env host schedule) (fun _ _ _ => true) true items
      transmitted (some ticks) = pooled schedule host items transmitted ticks := by
  unfold pooled ReleasePublic.pooledEntry ReleasePublic.pooled
  cases got : ReleasePublic.unpack items (some transmitted) with
  | none => rfl
  | some input =>
    simp only [PooledEntry.pooled, verifyInput, ReleasePublic.services, ReleaseInterpreter.bodyServices]
    by_cases ok : input.admissible ticks = true
    · simp only [funext (guarded_eq env available host schedule input (ReleasePublic.decoded_bounded ok))]
    · simp [guard, ok, failure]

theorem pooled_success (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (items : List (List UInt8)) (transmitted : Nat) (ticks : UInt32) (r : Receipt)
    (accepted : pooled schedule host items transmitted ticks = ⟨true,r.remaining,r⟩) :
    ReleaseVerifier.pooled env host (fun _ _ _ => true) true items transmitted (some ticks) =
      ⟨true,r.remaining,r⟩ := by
  rw [ReleaseVerifier.pooled_eq env available]
  unfold pooled ReleasePublic.pooled at accepted
  unfold ReleasePublic.pooled
  cases got : ReleasePublic.unpack items (some transmitted) with
  | none => rw [got] at accepted; cases accepted
  | some input =>
    rw [got] at accepted
    obtain ⟨adm,auth,initial,entry,done,finish⟩ := (success_iff ..).mp accepted
    refine (success_iff ..).mpr ⟨adm,auth,initial,entry,?_,finish⟩
    simp only [ReleaseInterpreter.bodyServices] at done ⊢
    obtain ⟨state, h, result⟩ := Option.map_eq_some_iff.mp done
    exact Option.map_eq_some_iff.mpr ⟨state, run_success _ _ _ _ _ _ h, result⟩

end RegScript.ExecutionReads
