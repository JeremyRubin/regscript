import RegScript.Nano.Curve.Route
import RegScript.Nano.Stack.StackStages
import RegScript.Nano.Mounted.Meter

namespace RegScript.NanoBase.WalkCurve
open ReleaseMachine

theorem cost_bound (w : Nat) (fit : w≤66) : cost w<2^32 := by
  have a : VM.units (1+6*w)≤50 := by unfold VM.units;omega
  have b : VM.units w≤9 := by unfold VM.units;omega
  have square := Nat.mul_le_mul b b
  unfold cost;rw [Nat.pow_two];omega

theorem explicitSource (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (h b : UInt8)
    (st : State) (fields : Bytes) (fam : h.toNat/16=11)
    (pos : 0<b.toNat) (fit : b.toNat≤66) (extent : fields.length=6*b.toNat) (domain : host.domain=VM.validDomain) :
    ReleaseMachine.ordinary host os offset h (35::b::fields) st=
      (WalkMeter.chargeState {st with code:=[]} (cost b.toNat) 0).bind (fun g =>
        if VM.validDomain b.toNat fields then some {g with curve:=.explicit b.toNat fields} else none) := by
  rw [FramedPolicy.ordinary _ _ _ _ _ _ _ fam (by decide)]
  change FramedPolicy.finish (ReleaseMachine.curve false host {st with code:=b::fields})=_
  have span : Wire.span (6*b.toNat) fields=some (fields,[]) := by simp [Wire.span,←extent]
  have nz : b.toNat≠0 := by omega
  have body : curve false host {st with code:=b::fields}=
      if fields.head?=some 0 then none else
      (debit (cost b.toNat) {st with code:=[]}).bind fun q =>
        if host.domain b.toNat fields then some ((),{q.2 with curve:=.explicit b.toNat fields}) else none := by
    simp only [curve,bind,StateT.bind,CSource.ReleaseEffects.choose_eq,ReleaseMachine.effects,codeByte,
      pure,StateT.pure,Option.bind_some,nz,if_false,guard,if_pos fit,CSource.ReleaseEffects.takeCode_eq,takeCode,span]
    by_cases head : fields.head?=some 0 <;>cases selected : host.domain b.toNat fields <;>
      simp [head,failure,StateT.failure,StateT.pure,cost] <;> rfl
  rw [body,domain]
  by_cases head : fields.head?=some 0
  · have bad : VM.validDomain b.toNat fields=false := by simp [VM.validDomain,head]
    simp [head,bad,FramedPolicy.finish]
  · rw [if_neg head]
    cases accepted : VM.validDomain b.toNat fields <;>by_cases funds : cost b.toNat≤st.remaining <;>
      simp [debit,funds,WalkMeter.chargeState,WalkMeter.paid,FramedPolicy.finish,guard]

end RegScript.NanoBase.WalkCurve
