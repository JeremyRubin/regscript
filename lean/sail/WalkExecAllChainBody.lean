import WalkExecAllChainRun

/-! The four fixed fields precede a counted selector list. Decode the
  whole list before charging for and running the chain. -/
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

variable {svc : Link.Services} {prior : State} {seed : Bytes}
  {p idx stop width size total helper target : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}

theorem chainResult.paid (ctx : VM.Context) (ord : Option Nat)
    (b source first endByte packed : UInt8) (tags : Bytes) (st : State) :
    let width := 1+packed.toNat/32
    let size := 1+packed.toNat%32
    chainResult ctx ord b source first endByte packed tags st =
      ((chainPrefix ord source first packed tags st).bind fun (xs, idx, parts, after) =>
        chainCharge xs idx endByte.toNat width size parts after).bind
          (chainOutput ctx b endByte.toNat width size) := by
  rw [chainResult.prefix]
  cases chainPrefix ord source first packed tags st with
  | none => rfl
  | some value =>
    obtain ⟨xs, idx, parts, after⟩ := value
    exact chainWrite.charge ctx b xs idx _ _ _ parts after

theorem BaseHandler.chain {r : Registers} {args : Bytes}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : ChainCode (loadLinked e.text 0) sites.hash helper writer)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte)
    (input : ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take start)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (fee : ChainFeeCode (loadLinked e.text 0) sites.hash)
    (write : StepWriter e lengths storage writer)
    (services : InstalledServices e svc)
    (external : readLE e.initial 8 e.workspace = 0)
    (model : ChainEffects svc.context effects)
    (family : b.toNat/16 = 14)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b args rest s w t r m (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 14 pos args rest s t m) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  obtain ⟨f, tags, rfl, size⟩ := chainFields initial.fields family
  have read := handler.chainRead code.layout select input segments fee.check external family size paid
    before initial ready
  rw [model.run k.ids pos b f tags (dispatchState st) family size paid.data.2.clean]
  by_cases canonical : f.canonical
  case neg =>
    rw [if_neg canonical] at read ⊢
    exact Link.ThroughServices.done read
  rw [if_pos canonical] at read ⊢
  have charged := handler.payChain code.layout fee read
  rw [chainResult.paid]
  have := f.widths.toNat_lt
  have := f.stop.toNat_lt
  exact handler.chainRun code write services (by omega) (by omega) (by omega) (by omega)
    (by omega) charged

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
