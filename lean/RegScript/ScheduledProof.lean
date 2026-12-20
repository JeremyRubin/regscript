import RegScript.Scheduled
import RegScript.BaseMode

namespace RegScript.Scheduled
open CSource PooledEntry

def Accounted (ticks : UInt32) (out : Observation) : Prop :=
  out = ReleasePublic.zero ∨
    out.ok = true ∧ out.balance = out.result.remaining ∧
      out.balance.toNat + out.result.spent.toNat = ticks.toNat

private theorem receipt (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (schedule : Option ByteArray) (host : ReleaseMachine.Host)
    (items : List Bytes) (transmitted : Nat) (ticks : UInt32) :
    Accounted ticks (ExecutionReads.pooled schedule host items transmitted ticks) := by
  generalize h : ExecutionReads.pooled schedule host items transmitted ticks = result
  have shape : result = ReleasePublic.zero ∨ ∃ r, result = ⟨true, r.remaining, r⟩ := by
    rw [← h]
    unfold ExecutionReads.pooled ReleasePublic.pooled
    cases ReleasePublic.unpack items (some transmitted) with
    | none => exact .inl rfl
    | some e =>
      simp only [pooled]
      split
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
  rcases shape with z | ⟨r, rfl⟩
  · exact .inl z
  exact .inr ⟨rfl, rfl, ReleaseVerifier.pooled_receipt env host _ _ _ _ _ _
    (ExecutionReads.pooled_success env available schedule host items transmitted ticks r h)⟩

/-- The executable verifier needs no allocator premise. Instantiate
the physical accounting proof with one always-backed workspace. -/
theorem accounted (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    Accounted ticks (verify tx idx witness ticks) := by
  let w : DeclaredWorkspace.Workspace := ⟨15,520,rfl,fun _ => 0,fun _ => some (fun _ => 0)⟩
  let clear : Driver.Scratch := ⟨fun _ => none, fun _ => none⟩
  let env : ReleaseVerifier.Environment := ⟨w,by decide +revert,.little,clear,clear⟩
  have available : env.workspace.available := fun _ _ _ => ⟨_, rfl⟩
  unfold verify present
  cases tx.inputs[idx.toNat]? with
  | none => exact .inl rfl
  | some input =>
    simp only [bind, Option.bind_some]
    cases ReleaseTransport.authenticate ZstdTransport.decode input.spent witness with
    | none => exact .inl rfl
    | some input =>
      match witness with
      | [] | [_] => exact .inl rfl
      | _::_::_ => exact receipt env available _ _ _ _ _

/-- The resident verifier excludes exactly the scheduled path before
execution. The other inputs retain their full observation, even when
the physical item is large or begins with the compression selector. -/
theorem resident (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    BaseMode.verifyUsing ZstdHost.decode Hash.sha256 tx idx witness ticks =
      if ((tx.inputs[idx.toNat]?).bind fun input =>
          ReleaseTransport.authenticate ZstdTransport.decode input.spent witness).any
          (fun resolved => resolved.schedule.isSome) then ReleasePublic.zero
      else verify tx idx witness ticks := by
  rw [← ZstdTransport.resident_eq]
  unfold BaseMode.verifyUsing BaseMode.verifyComparing ReleaseHost.presentedUsing verify present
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

end RegScript.Scheduled
