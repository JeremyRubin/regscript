import RegScript.NanoStackDepth
import RegScript.NanoBankPopSource

namespace RegScript.NanoBase.WalkStack
open ReleaseMachine

/-- FROMALT reads the alternate stack. The release handler reads the
newest row, decrements the same budget, then writes the destination
against the post-pop state (including a possible bank-zero push). -/
def withdraw (st : State) (dst : Nat) := (st.banks[1]?).bind (fun v =>
  (BankStorage.peek v.values 0).bind (fun x => (WalkMeter.chargeState st (VM.units x.length) 0).bind (fun paid =>
    (ReleaseMachine.write dst x (WalkBank.removed 1 v false paid)).map Prod.snd)))

theorem withdrawSource (host : ReleaseMachine.Host) (os : List Nat) (offset : Nat) (h : UInt8) (st : State) (header : h.toNat/16=11) :
    ReleaseMachine.ordinary host os offset h [26] st=withdraw {st with code:=[]} (h.toNat%16) := by
  let t := {st with code:=[]}
  let dst := h.toNat%16
  rw [FramedPolicy.ordinary host os offset h 26 [] st header (by decide)]
  change FramedPolicy.finish ((ReleaseMachine.pop 1 false t).bind (fun q =>
    (debit (VM.units q.1.length) q.2).bind (fun p => ReleaseMachine.write dst q.1 p.2)))=withdraw t dst
  unfold withdraw
  cases seen : t.banks[1]? with
  | none =>
    have gone : ReleaseMachine.pop 1 false t=none := by
      have bad : bank 1 t=none := by simp [bank,seen]
      simp only [ReleaseMachine.pop,bind,StateT.bind,bad,Option.bind_none]
    rw [gone];rfl
  | some v =>
    rw [WalkBank.popState 1 t v false seen]
    simp only [WalkBank.endAge,Bool.false_eq_true,if_false,Option.bind_some]
    cases selected : BankStorage.peek v.values 0 with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_some]
      by_cases fuel : VM.units x.length≤t.remaining
      · have cost : debit (VM.units x.length) (WalkBank.removed 1 v false t)=some ((),WalkBank.removed 1 v false (WalkMeter.paid t (VM.units x.length) 0)) := by
          change (if VM.units x.length≤t.remaining then _ else none)=_
          rw [if_pos fuel];rfl
        rw [cost,WalkMeter.chargeState,if_pos fuel,Option.bind_some]
        let paid := WalkBank.removed 1 v false (WalkMeter.paid t (VM.units x.length) 0)
        change FramedPolicy.finish (ReleaseMachine.write dst x paid)=(ReleaseMachine.write dst x paid).map Prod.snd
        cases saved : ReleaseMachine.write dst x paid with
        | none => rfl
        | some p =>
          obtain ⟨u,next⟩ := p;cases u
          have clear : next.code=[] := congrArg ReleaseMachine.State.code (MountedTrace.writeFields _ _ _ _ saved)
          simp [FramedPolicy.finish,clear,guard]
      · have cost : debit (VM.units x.length) (WalkBank.removed 1 v false t)=none := by
          change (if VM.units x.length≤t.remaining then _ else none)=_
          rw [if_neg fuel]
        rw [cost,WalkMeter.chargeState,if_neg fuel];rfl

end RegScript.NanoBase.WalkStack
