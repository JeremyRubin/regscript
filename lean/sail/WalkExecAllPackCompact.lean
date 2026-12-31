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
  {byte slice product bank : Nat}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
  (packed : PackedCode e.text e.start byte policy slice product bank)
  (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
  (write : StepWriter e lengths storage writer)
  (readCode : PolicyOp.Pack.ReadCode (loadLinked e.text 0) policy sites.operand sites.byte)

include handler packed route write readCode

theorem BaseHandler.packCompact (code : PolicyOp.Pack.Code (loadLinked e.text 0) policy)
    (model : PackEffects effects) (family : b.toNat/16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [44,sel] rest := by
  intro st s a z work calls cursor w paid
  have read := handler.packRead (kind := 44) (sel := sel) (format := 0) (rest := rest)
    packed route readCode family (.inl rfl) paid
  rw [model.compact _ _ _ _ (dispatchState st) family paid.data.2.clean, packCompactResult]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? sel).bind _) _
  cases which : SourceOp.value st.registers st.banks k.ids.head? sel <;> rw [which] at read
  · exact Link.ThroughMemory.done read
  rename_i xs
  dsimp only at read
  rw [if_neg (by decide)] at read
  obtain ⟨t, m, u, _, _, caller, sp, machine, _, dst, changed, ready,
    active, state, span, _, _, hit⟩ := read
  have result := code.run handler.move.move.entry.toLayout handler.move.image hit active state span
  obtain ⟨_, small, cost⟩ := packFee.compact (VM.unsigned xs.reverse).toUInt64
  dsimp only at result
  rw [cost] at result
  exact handler.finishPack (args := [44,sel]) (rest := rest) (xs := xs) write paid caller sp
    machine dst changed ready small result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
