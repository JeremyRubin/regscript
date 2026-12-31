import WalkExecAllShaOutput
import WalkExecAllHashState
import ExecStreamResult

/-! Replay both counter updates after the computation, then select
  the writer length. Updates keep the entire state, while finalization
  truncates the digest to the encoded width. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {v : Registers} {sha : Nat} {svc : Link.Services} {f : Fields} {raw out : Bytes}
  {parts : List Bytes} {effects : ReleaseControl.Effects State}
theorem StreamOutput.record
    (current : StreamOutput e t v m f raw parts out)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (finish : Stream.FinishCode (loadLinked e.text 0) ext sha writer)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10)
    (hit : Link.AtPC e.text e.domain s fuel (ext+488) v m)
    (encoding : Encoding args f)
    (ok : Sha.result raw parts (streamFinal f) f.framed = some out) :
    let z := hashReceipt e.v m 1 (streamBlocks f raw parts)
    let xs := streamOutput f out
    WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
      SourceOp.Borrow e.domain z (ExtensionOp.base t+17) xs ∧ xs.length ≤ 103 ∧
      ∃ q n, Link.AtPC e.text e.domain s n (ext+496) q z ∧
        ExtensionOp.Frame e.domain t q (e.start+144) z ∧ q 8 = t 10 ∧
        q 9 = t 13 ∧ q 13 = xs.length := by
  intro z xs
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have := entry.machine
  have := entry.top
  have := entry.high
  have := entry.room
  have := current.frame.stack.top
  have := current.frame.stack.fits 2
  have := caller.inner.top.trans caller.args.sp
  have same (i : Nat) (lo : ExtensionOp.base t ≤ i) (hi : i < e.v 2+22576) : z i = m i :=
    hashReceipt.outside _ _ _ _ _ (by omega)
  let q := recordRegs rv v (readLE m 4 (e.v 10+32)) (readLE m 4 (e.v 10+28))
  have step : Link.AtPC e.text e.domain s (fuel+7)
      (if streamFinal f = false then ext+496 else ext+495) q z := by
    apply hit.then_segment image (by decide)
    rw [finish.record, current.machine, machine, current.blocks,
      show rv.plus (e.v 10) 32 = e.v 10+32 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (e.v 10) 28 = e.v 10+28 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => entry.mapped i (by omega) (by omega)) rfl <|
      Link.Reaches.load (fun i lo hi => entry.mapped i (by omega) (by omega)) rfl <|
      Link.Reaches.store (addCounter.word _ _ _) <| Link.Reaches.store (addCounter.word _ _ _) ?_
    dsimp only
    simp only [current.update]
    split <;> exact Link.Reaches.tail _ _ _ _
  have fixed : Preserved v q := by
    unfold q recordRegs
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have frame := current.frame.keep (a := z) fixed (fun i lo hi => same i (by omega) (by omega))
  have width := Sha.result_size ok
  have limit : out.length ≤ 103 := by split at width <;> omega
  have bytes := current.value.keep (a := z) (fun i lo hi => same i (by omega) (by omega))
  have saved := caller.keep (a := z) (fun i live => same i (by omega) (by omega))
  unfold xs streamOutput
  cases final : streamFinal f with
  | false =>
    rw [if_pos final] at step
    exact ⟨saved, bytes, limit, q, _, step, frame, current.machine, current.dst, current.size⟩
  | true =>
    rw [final, if_neg (by decide)] at step
    rw [final, if_pos rfl] at width
    let r := truncateRegs q f.width
    have next : Link.AtPC e.text e.domain s (fuel+7+1) (ext+496) r z := by
      apply step.then_segment image (by decide)
      rw [finish.truncate, frame.sp,
        show rv.plus (ExtensionOp.base t) 1237 = ExtensionOp.base t+1237 from
          Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
        ((read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans current.width)
        (.tail _ _ _ _)
    have := encoding.bounds.2.2.1
    have len : (out.take f.width).length = f.width := by rw [List.length_take]; omega
    exact ⟨saved, bytes.take _, by rw [if_pos rfl, len]; omega, r, _, next,
      frame.put 13 _ (by decide), current.machine, current.dst, len.symm⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
