import RegScript.Nano.Signature.Opcode

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe TransactionFields ReleaseMachine OperandFrame

/-- A destination can change registers or banks. The digest cache,
remaining budget, and the three telemetry counters survive the write. -/
private theorem write_state (dst : Nat) (v : Bytes) (st next : State)
    (done_ : ReleaseMachine.write dst v st=some ((),next)) :
    next.cache=st.cache ∧ ExecMeter.ofState next=ExecMeter.ofState st := by
  by_cases push : dst=15
  · subst dst
    cases banks : st.banks with
    | nil =>
      have miss : ReleaseMachine.bank 0 st=none := by simp [ReleaseMachine.bank,banks]
      simp [ReleaseMachine.write,ReleaseMachine.push,bind,StateT.bind,miss] at done_
    | cons b rest =>
      rw [nativePush st v b rest banks] at done_
      split at done_ <;> try contradiction
      cases done_; exact ⟨rfl,rfl⟩
  · rw [nativeReg _ _ _ push] at done_
    split at done_ <;> try contradiction
    cases done_;exact ⟨rfl,rfl⟩

theorem result_state (tx : RegScript.Host.Tx) (id : UInt32) (leaf : Bytes) (ann : Option Bytes)
    (flag : UInt8) (dst : Nat) (st next : State) (cache : Native.DigestCache)
    (ran : writeResult tx id leaf ann flag dst st=some (cache,next)) :
    next.cache.view=cache ∧ ExecMeter.ofState next=ExecMeter.ofState st := by
  rw [writeResult] at ran
  cases lookup : CSource.Sighash.lookup (provider tx id leaf ann) st.cache flag with
  | none => rw [lookup] at ran; contradiction
  | some pair =>
    obtain ⟨d,c⟩ := pair
    simp only [lookup,bind,Option.bind_some] at ran
    cases wrote : ReleaseMachine.write dst d.val {st with cache:=c} with
    | none => rw [wrote] at ran; contradiction
    | some pair =>
      obtain ⟨u,fin⟩ := pair; cases u
      rw [wrote] at ran; cases ran
      obtain ⟨view,meter⟩ := write_state _ _ _ _ wrote
      exact ⟨congrArg CSource.Sighash.Cache.view view,meter⟩

theorem cache_eq_of_view {a b : CSource.Sighash.Cache} (eqn : a.view=b.view) : a=b := by
  cases a with
  | mk site mask slots =>
    cases b with
    | mk site' mask' slots' =>
      obtain ⟨rfl,rfl,bytes⟩ := Native.DigestCache.mk.inj eqn
      exact congrArg (CSource.Sighash.Cache.mk site mask) (funext fun i => Subtype.ext (congrFun bytes i))

end RegScript.NanoBase.WalkTransaction
