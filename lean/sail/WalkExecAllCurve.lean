import WalkExecAllCurveFinish
import WalkExecAllCurveRead
import WalkExecAllCurveModel
import WalkExecAllServiceRun
import ExecPolicyCurveExplicit
import ExecPolicyCurveNamed

/-! Bind both LOADCURVE branches to the effect header, preserving
  the descriptor and table for later signature operations. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {svc : Link.Services} {compact : Nat}

def serviceInvariant (e : Main) (svc : Link.Services) (lengths storage : Nat) : DataInvariant :=
  fun k pos wire st m => invariant e (Cells e lengths storage) k pos wire st m ∧
    ServiceView e svc st m

theorem BaseHandler.loadCurve
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : PolicyOp.Curve.ReadCode e.text e.bytes e.addr policy sites.byte)
    (named : PolicyOp.Curve.Named.Code e.text policy compact)
    (explicitCode : PolicyOp.Curve.ExplicitCode (loadLinked e.text 0) policy take)
    (leaf : Link.Leaf e.text take rsTakeBytes) (nonnull : e.caller 11 ≠ 0)
    (separate : AwayFromWorkspace e.workspace slots e.width (e.caller 11) e.program.length)
    (model : CurveEffects svc.domain effects)
    (assigned : ReleaseEffectFields.kind b = some 35)
    (framed : ReleaseEffectFields.frame 35 (args ++ rest) = some (.op args rest))
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w)
    (initial : EffectEntry e policy k pos b 35 (args ++ rest) s w z
      (Batch.unitCost work) (calls+1))
    (view : ServiceView e svc st a) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (serviceInvariant e svc lengths storage) k (pos+1+args.length) rest) := by
  obtain rfl := curveHeader assigned
  obtain ⟨width,fields,rfl,shape,read⟩ := handler.curveRead code nonnull framed paid initial
  have clean : (dispatchState st).code = [] := paid.data.2.clean
  have layout := handler.move.move.entry.toLayout
  by_cases wide : 66 < width.toNat
  · rw [if_pos wide] at read
    rw [model.run _ _ _ _ _ clean, curveResult, if_neg (by omega), if_pos (.inl wide)]
    exact ServiceRun.reject read
  rw [if_neg wide] at read
  obtain ⟨t,m,u,_,caller,call,held,live,machine,input,nz,room,safe,start,size,stored,span,hit⟩ := read
  unfold CurveFields at shape
  by_cases zero : width = 0
  · subst width
    rw [if_pos rfl] at shape hit
    obtain ⟨id,rfl,valid⟩ := shape
    rw [model.named _ _ _ _ clean valid]
    obtain ⟨_,answer,advanced,tag,sizeWord,ptr,len,outside⟩ := named.run layout hit live machine
      input.header input.above input.below input.wire input.input input.apart valid
    exact Link.ThroughServices.done
      (handler.namedFinish paid view caller call held valid answer advanced tag sizeWord ptr len outside)
  rw [if_neg zero] at shape hit
  have positive : 1 ≤ width.toNat := Nat.pos_of_ne_zero (fun h => zero (UInt8.toNat.inj h))
  have small := Nat.le_of_not_gt wide
  obtain ⟨_,ptr,limit,mapped,slot,context,service,external,stack,away⟩ :=
    view.domain handler.ctrl.entry paid.writes held call.machine call.sp call.reader
  have run := explicitCode.run (h := svc) layout leaf hit live machine input.header input.above
    input.below input.input input.apart nz (by simp) start size stored span
    positive small shape ptr limit mapped slot context service external stack away safe
  rw [model.run _ _ _ _ _ clean, curveResult, if_neg (by omega)]
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  by_cases bad : fields.head? = some 0
  · rw [if_pos (.inr (.inr bad))]
    rw [if_pos (.inl bad)] at run
    exact ServiceRun.reject (handler.curveReject paid caller call held
      (PolicyOp.Curve.fieldRAM.keep live.stack) (.inl rfl) run)
  rw [if_neg (not_or.mpr ⟨wide,not_or.mpr ⟨fun ne => ne shape,bad⟩⟩)]
  have fee : PolicyOp.Curve.explicitFee width.toNat = curveFee width.toNat := rfl
  rw [fee] at run
  split <;> rename_i short
  · rw [if_pos (.inr (by omega))] at run
    exact ServiceRun.reject (handler.curveReject paid caller call held
      (PolicyOp.Curve.fieldRAM.keep live.stack) (.inl rfl) run)
  rw [if_neg (not_or.mpr ⟨bad,by omega⟩)] at run
  apply Link.ThroughServices.bind run
  intro back answer
  by_cases yes : svc.domain width.toNat fields = true
  · rw [if_pos yes] at answer ⊢
    exact Link.ThroughServices.done (handler.explicitFinish separate paid view caller call held live.stack
      input safe span positive small shape (Nat.le_of_not_gt short) answer)
  rw [if_neg yes] at answer ⊢
  exact Link.ThroughServices.done (handler.curveReject paid caller call held
    (PolicyOp.Curve.fieldRAM.keep live.stack) (.inr ⟨_,rfl⟩) answer)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
