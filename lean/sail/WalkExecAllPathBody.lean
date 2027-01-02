import WalkExecAllPathPay
import WalkExecAllPathFinish

/-! Both PATH encodings can refer to a stream or register node.
  Connect the charged spans to the optional leaf and all sibling levels. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

variable {svc : Link.Services} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {table p q sib width size depth leaf index : Nat} {pre node siblings : Bytes}
theorem BaseHandler.path
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : PathCode (loadLinked e.text 0) sites.hash writer)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte)
    (read : PathReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source)
    (input : PathNodeCode (loadLinked e.text 0) sites.hash sites.source take)
    (fee : PathFeeCode (loadLinked e.text 0) sites.hash)
    (write : StepWriter e lengths storage writer)
    (installed : InstalledServices e svc) (model : PathEffects svc.context effects) :
    ServiceBaseBody svc e (Cells e lengths storage) effects defs sites 7 := by
  intro k pos b args rest st s a z work calls cursor w t r m family paid before initial ready
  obtain ⟨f, rfl⟩ := pathFields initial.fields family
  have charged := handler.payPath code.layout fee code.init select read input family paid
    before initial ready
  rw [model.run k.ids pos b f (dispatchState st) family paid.data.2.clean]
  by_cases canonical : f.canonical
  case neg =>
    rw [if_neg canonical] at charged ⊢
    exact Link.ThroughServices.done charged
  rw [if_pos canonical] at charged ⊢
  rw [pathResult.setup]
  cases setup : pathSetup k.ids.head? f.pre f.index f.mode f.widths f.node (dispatchState st) with
  | none =>
    rw [setup] at charged
    exact Link.ThroughServices.done charged
  | some value =>
    obtain ⟨pre,index,node,siblings,after⟩ := value
    rw [setup] at charged
    obtain ⟨v,u,a,_,_,_,p,q,sib,caller,abi,current,header,live,dst,hit,fits,single,
      source,low,high,positive,bound,limit,nodeLen,siblingsLen,preBytes,preSafe,nodeBytes,
      nodeSafe,siblingBytes,siblingSafe⟩ := charged
    obtain ⟨data,first⟩ := handler.pathData abi current installed installed.aligned live.stack
      header low high positive bound limit nodeLen siblingsLen preBytes preSafe nodeBytes
      nodeSafe siblingBytes siblingSafe
    rw [Option.bind_some]
    exact handler.pathFinish code write caller abi current data header first live dst hit
      fits single source

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
