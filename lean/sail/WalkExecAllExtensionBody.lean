import WalkExecAllExtensionShape
import WalkExecAllExtensionPolicy
import WalkExecAllTxGetBody
import WalkExecAllTrimBody
import WalkExecAllLoadPathBody
import WalkExecAllJoinBody
import WalkExecAllInitialState
import WalkExecInitialLinked
import WalkExecAllRelease
import VerifierExecExtensionLoadPath
import VerifierExecExtensionTrim
import VerifierExecJoin
import VerifierExecSegment
import VerifierExtended

/-! Each activated extension runs at its dispatch address. Location
  offsets matter for legacy effects that read a code position. An
  assigned extension reads only its own framed operands. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 180000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

private theorem changeEffects {src dst : ReleaseControl.Effects State}
    (same : dst.ordinary k.ids pos b args = src.ordinary k.ids pos b args)
    (step : ServiceOrdinaryStep svc e (Cells e lengths storage) src defs k pos b args rest) :
    ServiceOrdinaryStep svc e (Cells e lengths storage) dst defs k pos b args rest := by
  intro st s a z work calls cursor w paid
  have run := step paid
  simp only [ServiceRun, Main.model] at run ⊢
  rw [same]
  exact run

private theorem locatedStep {op : Extensions.Opcode} (loc : ReleaseControl.Directory)
    (selected : Extensions.opcode b args = some op)
    (step : ServiceOrdinaryStep svc e (Cells e lengths storage)
      (Extensions.services svc.txContext host) defs k pos b args rest) :
    ServiceOrdinaryStep svc e (Cells e lengths storage)
      ((Extensions.services svc.txContext host).located loc) defs k pos b args rest := by
  exact changeEffects (by simp [ReleaseControl.Effects.located, Extensions.services, selected]) step

variable {domain : Nat → Prop} {caller : Registers} {pc owner workspace length : Nat}
  {initial : RAM} {program : Bytes} {dir : ReleaseControl.Directory} {act : Activation}

theorem Setup.extensionBody
    (env : Setup domain v caller pc program workspace slots 520 initial work)
    (host : ReleaseMachine.Host) (loc : ReleaseControl.Directory)
    (installed : InstalledServices
      (releaseAt domain v caller pc owner program dir workspace 520 length initial work act) svc)
    (data : TransactionData
      (releaseAt domain v caller pc owner program dir workspace 520 length initial work act) svc)
    (stream : StreamBody svc
      (releaseAt domain v caller pc owner program dir workspace 520 length initial work act)
      lengths storage host defs extensionPC)
    (tap : TapBody svc
      (releaseAt domain v caller pc owner program dir workspace 520 length initial work act)
      lengths storage host defs extensionPC) :
    let e := releaseAt domain v caller pc owner program dir workspace 520 length initial work act
    ExtensionBody svc e (Cells e lengths storage)
      ((Extensions.services svc.txContext host).located loc) defs := by
  intro e k pos b args rest op selected other fields
  obtain ⟨base,write⟩ := env.handlers (act := act) (owner := owner) (dir := dir) (length := length)
    (lengths := lengths) (storage := storage) rfl
  have back : address (5263+17) < 2^64 := by decide
  have active := ExtensionShape.framed e selected fields
  have shape := ExtensionShape.ofOpcode active
  apply locatedStep loc active
  cases op with
  | chain => contradiction
  | initial =>
    have value : ValueWriter e lengths storage (Extensions.services svc.txContext host) defs 3320 :=
      write.value verifier_replay.control env.input.toDequeCaller env.stack env.arena
    intro st s a z budget calls cursor w paid
    exact (initialStep (e := e) (k := k) (pos := pos) exec_constant exec_initial env.input.toDequeCaller
      rfl rfl value selected fields paid).services
  | trim =>
    change b = 0x5f at shape
    subst b
    intro st s a z budget calls cursor w paid
    obtain ⟨t,u,m,entry⟩ := base.directExtension verifier_extended (by decide) paid
    exact (base.trim extended_simple extension_layout extension_trim_route extension_trim
      extension_word back rfl fields entry).services
  | loadPath =>
    change b = 0xcf at shape
    subst b
    intro st s a z budget calls cursor w paid
    obtain ⟨t,u,m,entry⟩ := base.directExtension verifier_extended (by decide) paid
    exact base.loadPath extended_simple extension_layout extension_loadpath extension_word back
      installed data rfl fields entry
  | join =>
    obtain ⟨family,header,site⟩ := shape
    intro st s a z budget calls cursor w paid
    obtain ⟨t,u,m,entry⟩ := base.directExtension verifier_extended header paid
    rw [site] at entry
    obtain ⟨_,hit⟩ := entry.hit
    exact (base.join segment_code join_code join_calls join_copy extension_layout write family fields
      entry.ready entry.caller entry.machine entry.reader entry.dst
      ⟨entry.frame,entry.state,entry.dest,entry.table⟩ entry.rd entry.execute hit).services
  | stream =>
    obtain ⟨family,header,site⟩ := shape
    intro st s a z budget calls cursor w paid
    obtain ⟨t,u,m,entry⟩ := base.directExtension verifier_extended header paid
    rw [site] at entry
    exact stream family fields installed entry
  | txGet =>
    obtain ⟨family,kind,args,rfl,row⟩ := shape
    intro st s a z budget calls cursor w paid
    obtain ⟨t,u,m,tag,entry⟩ := base.prefixedExtension verifier_extended
      (txPrefix (e := e) (sites := releaseBaseSites) verifier_extended unary_code family row) (.inl row) paid
    rw [Extended.txSite row] at entry
    exact base.txGet extended_simple extension_layout extension_txget
      extension_word back write data (paid.before.services installed).table family tag row fields entry
  | tapBranch =>
    obtain ⟨family,args,rfl⟩ := shape
    intro st s a z budget calls cursor w paid
    obtain ⟨t,u,m,_,entry⟩ := base.prefixedExtension verifier_extended
      (tapPrefix (e := e) (sites := releaseBaseSites) verifier_extended verifier_replay.move family) (.inr rfl) paid
    exact tap family fields entry

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
