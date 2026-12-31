import WalkExecAllTxGetState

namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.TxGet

variable {cpu : Cpu} {ptr : Nat}

theorem ExtensionEntry.txWriteCall
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+415) w t u)
    (invoke : Write e.text e.domain cpu (entry u ext) v (ext+420) txget writer z ptr xs) :
    WriteCall e cpu v z writer (txget+47) (b.toNat%16) ptr xs := by
  refine ⟨?_,invoke.link,invoke.machine.trans (h.state.trans h.machine),
    invoke.destination.trans (h.dest.trans h.dst),invoke.ptr,invoke.length,invoke.span,invoke.hit⟩
  intro i
  obtain ⟨_, hit⟩ := invoke.hit
  by_cases live : 0 < i ∧ i < 32
  · exact hit.fits i live
  have quiet : volatile i = false := by simp [volatile]; omega
  have inner : i ∉ (ExtensionOp.Nested.slots 64).map Prod.fst := by
    simp [ExtensionOp.Nested.slots]; omega
  have outer : i ∉ ExtensionOp.slots.map Prod.fst := by simp [ExtensionOp.slots]; omega
  have nonarg : entry u ext i = u i := by
    unfold entry put
    simp only [if_neg (show i ≠ 1 by omega),if_neg (show i ≠ 10 by omega),
      if_neg (show i ≠ 11 by omega),if_neg (show i ≠ 12 by omega)]
  rw [invoke.fixed i quiet (by omega) inner,nonarg,h.frame.fixed i quiet (by omega) outer]
  exact h.frame.stack.fits i

theorem ExtensionEntry.txCommit
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+415) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (write : StepWriter e lengths storage writer)
    (valid : TransactionSpan e ptr xs ∧ xs.length ≤ 520 ∧ VM.units xs.length ≤ st.remaining)
    (same : ExtensionOp.TxGet.Scope (entry u ext) z
      (receipt (entry u ext) m (bodyCost work (VM.units xs.length))))
    (after : OperandReader (u 18) (e.caller 11+e.activation.origin e.dir)
      (pos+(args++rest).length) z rest)
    (invoke : Write e.text e.domain cpu (entry u ext) v (ext+420) txget writer z ptr xs) :
    Link.ThroughMemory e.text e.domain (fun back => ∃ z' ok,
      Batch.CallResult e.text e.domain back v (txget+47) z' ok ∧
      (∀ i, v 2 ≤ i → i < t 2 → z' i = z i) ∧
      TxStore e lengths storage k (pos+args.length) rest b st calls cursor w t (some xs) ok z') cpu := by
  obtain ⟨current,saved⟩ := h.txState handler valid.2.2 same after
  have source : WriterSource e v ptr xs := fun _ => .inr (.inr (.inr (.inl valid.1)))
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.sp
  have := invoke.stack.top
  have := invoke.sp
  have sp : entry u ext 2 = u 2 := rfl
  have := handler.space.room
  have run := write current (h.txWriteCall invoke) (by omega) source valid.2.1
  refine run.map ?_
  rintro last ⟨r,call,spills,unchanged,out⟩
  refine ⟨r,_,call,fun i lo hi => unchanged i lo (by omega),saved.keep spills,rfl,?_⟩
  change (match txWrite st b xs with
    | none => CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial r
    | some next => WriteState e lengths storage k (pos+args.length) rest next r
        (bodyCost work (VM.units xs.length)) calls cursor) at out
  simp only [Option.bind_some]
  cases eq : txWrite st b xs with
  | none => rw [eq] at out; exact out
  | some next => rw [eq] at out; exact ⟨_,out⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
