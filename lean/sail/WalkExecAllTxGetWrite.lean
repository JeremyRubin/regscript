import WalkExecAllTxGetState

namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.TxGet

variable {cpu : Cpu} {ptr : Nat}

theorem ExtensionEntry.txWriteCall
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+81) w t u (u 20))
    (invoke : Write e.text e.domain cpu u v ext writer z ptr xs) :
    WriteCall e cpu v z writer (ext+111) (b.toNat%16) ptr xs := by
  refine ⟨?_,invoke.link,invoke.machine.trans (h.state.trans h.machine),
    invoke.destination.trans (h.dest.trans h.dst),invoke.ptr,invoke.length,invoke.span,invoke.hit⟩
  intro i
  obtain ⟨_, hit⟩ := invoke.hit
  by_cases live : 0 < i ∧ i < 32
  · exact hit.fits i live
  have quiet : volatile i = false := by simp [volatile]; omega
  have outer : i ∉ ExtensionOp.slots.map Prod.fst := by simp [ExtensionOp.slots]; omega
  rw [invoke.held i (by omega) quiet,h.frame.fixed i quiet (by omega) outer]
  exact h.frame.stack.fits i

theorem ExtensionEntry.txCommit
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+81) w t u (u 20))
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (write : StepWriter e lengths storage writer)
    (valid : TransactionSpan e ptr xs ∧ xs.length ≤ 520)
    (same : ExtensionOp.TxGet.Scope u z m)
    (after : OperandReader (u 18) (e.caller 11+e.activation.origin e.dir)
      (pos+(args++rest).length) z rest)
    (invoke : Write e.text e.domain cpu u v ext writer z ptr xs) :
    Link.ThroughMemory e.text e.domain (fun back => ∃ z' ok,
      Batch.CallResult e.text e.domain back v (ext+111) z' ok ∧
      (∀ i, v 2 ≤ i → i < t 2 → z' i = z i) ∧
      TxStore e lengths storage k (pos+args.length) rest b st calls cursor w t (some xs) ok z') cpu := by
  obtain ⟨current,saved⟩ := h.txState handler same after
  have source : WriterSource e v ptr xs := fun _ => .inr (.inr (.inr (.inl valid.1)))
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.sp
  have sp : v 2 = u 2 := invoke.held 2 (by decide) rfl
  have := handler.space.room
  have run := write current (h.txWriteCall invoke) (by omega) source valid.2
  refine run.map ?_
  rintro last ⟨r,call,spills,unchanged,out⟩
  refine ⟨r,_,call,fun i lo hi => unchanged i lo (by omega),saved.keep spills,rfl,?_⟩
  change (match writeValue st b xs with
    | none => CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial r
    | some next => WriteState e lengths storage k (pos+args.length) rest next r work calls cursor) at out
  simp only [Option.bind_some]
  cases eq : writeValue st b xs with
  | none => rw [eq] at out; exact out
  | some next => rw [eq] at out; exact ⟨_,out⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
