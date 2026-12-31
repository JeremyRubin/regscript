import RegScript.ActiveBase
import RegScript.ActivePaths
import RegScript.ExecutionActive
import RegScript.ScheduledProof

namespace RegScript.Scheduled
open CSource PooledEntry

/-- The funded CLI receives one witness, so only that input's
authenticated path is available for indexed operations. -/
def singlePaths (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) : ReleaseHost.Paths tx :=
  let current := do
    let input ← tx.inputs[idx.toNat]?
    let resolved ← ReleaseTransport.authenticate ZstdTransport.decode input.spent witness
    ReleaseHost.selectedPath resolved.envelope witness
  fun i => if i.val = idx.toNat then current else none

/-- Raw, resident and scheduled presentations share the active reader,
the current transaction and the same authenticated sibling paths. -/
def active (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (paths : ReleaseHost.Paths tx)
    (ticks : UInt32) : Observation :=
  ReleaseHost.withInput tx idx witness paths fun ctx =>
    present ZstdTransport.decode (fun schedule host items size ticks =>
      ReleasePublic.pooled (ExecutionReads.activeRun ctx schedule) host (fun _ _ _ => true)
        true items size (some ticks)) tx idx witness ticks

theorem active_resident (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (paths : ReleaseHost.Paths tx) (ticks : UInt32) :
    BaseMode.active ZstdHost.decode tx idx witness paths ticks =
      if ((tx.inputs[idx.toNat]?).bind fun input =>
          ReleaseTransport.authenticate ZstdTransport.decode input.spent witness).any
          (fun resolved => resolved.schedule.isSome) then ReleasePublic.zero
      else active tx idx witness paths ticks := by
  rw [← ZstdTransport.resident_eq]
  unfold BaseMode.active BaseMode.activeComparing active ReleaseHost.withInput
  split
  · unfold ReleaseHost.presentedUsing present
    rw [ZstdTransport.decode_eq]
    cases tx.inputs[idx.toNat]? with
    | none => rfl
    | some input =>
      simp only [bind, Option.bind_some]
      have eq := ReleaseTransport.authenticate_resident ZstdTransport.spec input.spent witness
      unfold ReleaseHost.authenticateWith at eq
      rw [← eq]
      cases ReleaseTransport.authenticate ZstdTransport.spec input.spent witness with
      | none => rfl
      | some r =>
        obtain ⟨e, sched⟩ := r
        cases sched with
        | some => rfl
        | none =>
          match witness with
          | [] | [_] | _::_::_ => rfl
  · split <;> rfl

private theorem activeReceipt (ctx : Extensions.TxGet.Context) (schedule : Option ByteArray)
    (host : ReleaseMachine.Host) (items : List Bytes) (transmitted : Nat) (ticks : UInt32) :
    Accounted ticks (ReleasePublic.pooled (ExecutionReads.activeRun ctx schedule) host
      (fun _ _ _ => true) true items transmitted (some ticks)) := by
  unfold ReleasePublic.pooled
  cases ReleasePublic.unpack items (some transmitted) with
  | none => exact .inl rfl
  | some i =>
    let svc := ReleaseInterpreter.bodyServices (ExecutionReads.activeRun ctx schedule) host
      (fun _ _ _ => true) true
    change Accounted ticks (pooled i ticks svc)
    cases ok : verifyInput i ticks svc with
    | none => left; rw [pooled, ok]; rfl
    | some r =>
      have yes : pooled i ticks svc = ⟨true, r.remaining, r⟩ := by rw [pooled, ok]
      rw [yes]
      refine .inr ⟨rfl,rfl,?_⟩
      obtain ⟨valid,_,entry,paid,ran,_⟩ := (success_iff ..).mp yes
      have balance := (entry_arithmetic (ReleasePublic.decoded_bounded valid) paid).2.2
      simp only [svc, ReleaseInterpreter.bodyServices] at ran
      obtain ⟨s, done, rfl⟩ := Option.map_eq_some_iff.mp ran
      have plain := ExecutionReads.activeRun_success ctx schedule host _ _ _ s done
      have left := (ReleaseMachine.activeCounters ctx host _ _ _ s plain).1
      have bound := ticks.toNat_lt
      have exactCost (n : Nat) (h : n ≤ ticks.toNat) : n.toUInt32.toNat = n :=
        UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
      simp only [ReleaseInterpreter.bodyReceipt, UInt32.toNat_add,
        exactCost s.remaining (by omega), exactCost (entry.remaining.toNat - s.remaining) (by omega)]
      omega

theorem active_accounted (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (paths : ReleaseHost.Paths tx) (ticks : UInt32) :
    Accounted ticks (active tx idx witness paths ticks) := by
  unfold active ReleaseHost.withInput
  split
  · unfold present
    cases tx.inputs[idx.toNat]? with
    | none => exact .inl rfl
    | some input =>
      simp only [bind, Option.bind_some]
      cases ReleaseTransport.authenticate ZstdTransport.decode input.spent witness with
      | none => exact .inl rfl
      | some resolved =>
        match witness with
        | [] | [_] => exact .inl rfl
        | _::_::_ => exact activeReceipt _ _ _ _ _ _
  · exact .inl rfl

end RegScript.Scheduled
