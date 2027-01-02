import WalkExecAllPackCompactWrite
import ExecPolicyPackCompact

/-! The compact format has no explicit format byte. The selector is
  the last argument, including on the malformed-width path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor : Nat}
  {b format sel : UInt8} {work : Work} {calls : UInt32} {args rest xs out : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {byte : Nat}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
  (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
  (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
  (write : StepWriter e lengths storage writer)
  (readCode : PolicyOp.Pack.ReadCode (loadLinked e.text 0) policy sites.operand sites.byte)

include handler unary route write readCode

theorem BaseHandler.packCompact (code : PolicyOp.Pack.Code (loadLinked e.text 0) policy)
    (entered : UnaryEntry e policy k (pos+1+args.length) b 44 sel format rest s z
      (Batch.unitCost work) (calls+1) w)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (packCompactResult k.ids.head? b sel (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have read := handler.packRead (kind := 44) (sel := sel) (format := format) (rest := rest)
    unary route readCode (.inl rfl) entered paid
  unfold packCompactResult
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? sel).bind _) _
  cases which : SourceOp.value st.registers st.banks k.ids.head? sel <;> rw [which] at read
  · exact Link.ThroughMemory.done read
  rename_i xs
  dsimp only at read
  rw [if_neg (fun h => h.1 rfl)] at read
  obtain ⟨t, m, u, _, _, caller, sp, machine, _, dst, changed, ready,
    active, state, span, _, _, hit⟩ := read
  have result := code.run handler.move.move.entry.toLayout handler.move.image hit active state span
  obtain ⟨_, small, cost⟩ := packFee.compact (VM.unsigned xs.reverse).toUInt64
  dsimp only at result
  rw [cost] at result
  exact handler.finishPack (args := args) (rest := rest) (xs := xs) unary write paid caller sp
    machine dst changed ready small result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
