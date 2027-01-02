import WalkExecAllAluModel
import WalkExecAllUnaryModel
import WalkExecUnaryCall
import WalkExecAllUnaryWrite
import WalkExecAllValueWriter
import WalkExecAllMoveStep

/-! Dispatch covers the NOT truth scan and the one-word result. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h m : RAM} {lengths storage slots pos cursor : Nat} {b tag sel op fmt : UInt8}
  {work : Work} {calls : UInt32} {args tail rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}

theorem BaseHandler.packedNot {putBool : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (linked : PolicyOp.Unary.Linked e.text e.bytes e.addr policy sites.operand sites.source putBool)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (model : NotEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (entered : UnaryEntry e policy k (pos+1+args.length) b 10 sel fmt rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos (policyHeader b) [10,sel] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have run := handler.unaryCall unary linked entered paid
  rw [model _ _ _ _ (dispatchState st) (policyHeader_fields b).1 paid.data.2.clean]
  simp only [pricedWrite_header]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? sel).bind
    fun xs => pricedWrite (dispatchState st) b (notValue xs) 0) _
  cases found : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    rw [found] at run
    exact Link.ThroughMemory.done run
  | some xs =>
    simp only [found] at run
    have fits : (notValue xs).length ≤ 520 := by rw [notValue.length]; decide
    rw [Option.bind_some, pricedWrite, if_pos fits, if_pos (Nat.zero_le _)]
    obtain ⟨m, r, t, read, state, saved, callArgs, spills, hit⟩ := run
    obtain ⟨p, u, written, next, call, sp, returned⟩ :=
      unaryWrite hit (localResume saved handler.control.effect unary callArgs spills) state
        handler.ctrl.entry handler.space handler.origin handler.control linked.code put
    refine write (args := args) (rest := rest) (xs := notValue xs) paid call
      (written.trans read) (by simpa [bodyCost] using next) sp ?_ fits (Nat.zero_le _) returned
    intro _
    exact .inl ⟨by omega, by rw [notValue.length]; omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
