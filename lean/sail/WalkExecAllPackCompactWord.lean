import WalkExecAllPackCompactWrite
import ExecPolicyPackWord

/-! A missing source or unknown format rejects before the conversion.
  All three legal formats reuse the compact writer protocol. -/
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

private theorem invalidPack (format : UInt8) (bad : 2 < format.toNat) (x : UInt64) :
    ReleaseWords.pack format x = none := by
  unfold ReleaseWords.pack
  split <;> first | rfl | exact False.elim (Nat.not_le_of_lt bad (by decide))

include handler packed route write readCode

theorem BaseHandler.pack {helper : Nat}
    (wordCode : PolicyOp.Pack.WordCode (loadLinked e.text 0) policy helper)
    (encode : PolicyOp.Unpack.Encode e.text helper)
    (model : PackEffects effects) (family : b.toNat/16 = 11) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [46,sel,format] rest := by
  intro st s a z work calls cursor w paid
  have read := handler.packRead (kind := 46) (sel := sel) (format := format) (rest := rest)
    packed route readCode family (.inr (.inr rfl)) paid
  rw [model.pack _ _ _ _ _ (dispatchState st) family paid.data.2.clean, packResult]
  change Run _ _ ((SourceOp.value st.registers st.banks k.ids.head? sel).bind _) _
  cases which : SourceOp.value st.registers st.banks k.ids.head? sel <;> rw [which] at read
  · exact Link.ThroughMemory.done read
  rename_i xs
  rw [Option.bind_some]
  dsimp only at read
  split at read
  · rename_i bad
    rw [invalidPack format bad.2, Option.bind_none, ite_self]
    exact Link.ThroughMemory.done read
  obtain ⟨t, m, u, _, _, caller, sp, machine, _, dst, changed, ready,
    active, state, span, _, fmt, hit⟩ := read
  obtain ⟨choice, _, valid⟩ := fmt (by decide)
  obtain ⟨out, ok⟩ := PolicyOp.Pack.packExists valid (VM.unsigned xs.reverse).toUInt64
  have small := packBound ok
  have result := wordCode.run encode handler.move.move.entry.toLayout handler.move.image
    hit active state span choice ok small
  rw [ok, Option.bind_some]
  rw [packFee.units small] at result
  exact handler.finishPack (args := [46,sel,format]) (rest := rest) (xs := xs) write paid caller sp
    machine dst changed ready small result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
