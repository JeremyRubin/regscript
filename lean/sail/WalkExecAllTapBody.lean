import WalkExecAllTapRead
import WalkExecAllTapFold
import WalkExecAllTapModel
import WalkExecAllTapWrite
import WalkExecAllExtensionCases
import WalkExecAllRelease
import VerifierExecTapCode
import VerifierExecTapRoute
import VerifierWalkExtendedSimple
import VerifierExecExtensionWord
import VerifierExecShaResumeCode
import VerifierExecShaUpdateCode

/-! Check the linked node and depth reads against the ordinary evaluator,
  run each reached TapBranch hash and return the writer's actual status. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b id src sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {v w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {depth first p : Nat}

open ExtensionOp

variable {svc : Link.Services} {sha update : Nat}

theorem BaseHandler.tap
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : Tap.Route (loadLinked e.text 0) ext start)
    (code : Tap.Code (loadLinked e.text 0) start sites.byte sites.operand word sha writer)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (stream : Sha.Resume.Code (loadLinked e.text 0) sha update)
    (compress : Sha.Update.Code (loadLinked e.text 0) update)
    (write : StepWriter e lengths storage writer)
    (bytes : e.bytes = rodata) (back : address (word+17) < 2^64)
    (below : 0x1c550 ≤ e.v 2-execStackDepth) :
    TapBody svc e lengths storage host defs ext := by
  intro k pos b args rest st s a m work calls cursor w t u family fields entry
  obtain ⟨dst,src,id,sel,rfl⟩ := tapFields fields
  rw [tapModel svc.txContext host k.ids pos b src id sel st family dst
    entry.ready.cells.clean entry.ready.cells.rows.limit]
  have read := handler.tapRead simple layout route code resolve back below dst
    (src := src) (id := id) (sel := sel) (rest := rest) entry
  cases operands : (do
      let node ← SourceOp.value st.registers st.banks k.ids.head? src
      guard (node.length = 32)
      let n ← number st k.ids.head? sel
      return (node,n)) with
  | none =>
    rw [operands] at read
    exact ServiceRun.reject read
  | some pair =>
    obtain ⟨node, depth⟩ := pair
    rw [operands] at read
    obtain ⟨v,q,z,n,p,caller,state,input,valid,source,safe,hit⟩ := read
    apply Run.services
    simp only [bind, Option.bind_some]
    unfold Run
    refine handler.tapFold code stream compress bytes below state caller hit input valid safe ?_ ?_
    · intro cpu f y rejected step frame status
      rw [rejected]
      exact Link.ThroughMemory.done (caller.reject handler layout route code frame status step state.kept)
    intro cpu f y out ptr bank root first d result found row enough funds touch head count
      step output location kept
    rw [result]
    have updated := state.tapCommitted handler caller entry.machine found row enough funds
      touch head count
    have inside := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose state.cells.rows.limit
    have updatedCaller := caller.afterFold handler inside touch kept
    exact handler.tapWrite (effects := Extensions.services svc.txContext host) (defs := defs)
      layout route code write updated updatedCaller step output source location

variable {domain : Nat → Prop} {caller : Registers} {owner workspace length pc : Nat}
  {program : Bytes} {dir : ReleaseControl.Directory} {act : Activation}

theorem Setup.tapBody
    (env : Setup domain v caller pc program workspace slots 520 m work)
    (below : 0x1c550 ≤ v 2-execStackDepth) :
    TapBody svc
      (releaseAt domain v caller pc owner program dir workspace 520 length m work act)
      lengths storage host defs extensionPC := by
  obtain ⟨base, write⟩ := env.handlers (act := act) (owner := owner) (dir := dir)
    (length := length) (lengths := lengths) (storage := storage) rfl
  exact base.tap extended_simple extension_layout tapbranch_route tapbranch_code extension_word
    sha_resume_code sha_update_code write rfl (by decide) below

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
