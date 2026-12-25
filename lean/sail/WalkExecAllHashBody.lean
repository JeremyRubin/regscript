import WalkExecAllHashVectorPrepare
import WalkExecAllHashVectorDone

/-! Match the packed HASH operation to the linked vector reader,
  the charged service request and the final writer for all destinations. -/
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

theorem hashResult.vector (ctx : VM.Context) (ord : Option Nat) (b : UInt8)
    (width : Nat) (tags : Bytes) (st : State) :
    hashResult ctx ord b width tags st =
      ((SegmentOp.decode ord tags st).bind fun (parts, after) => vectorFee parts after).bind
        (vectorOutput ctx width b) := by
  unfold hashResult
  cases SegmentOp.decode ord tags st with
  | none => rfl
  | some value =>
    obtain ⟨parts, after⟩ := value
    simp only [Option.bind_some, vectorFee]
    split
    · split <;> rfl
    rfl

theorem BaseHandler.hash {r : Registers} {args : Bytes}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (header : HashOp.HeaderCode (loadLinked e.text 0) sites.hash sites.byte start)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (length : LengthCode (loadLinked e.text 0) sites.hash)
    (fee : FeeCode (loadLinked e.text 0) sites.hash)
    (code : VectorCallCode (loadLinked e.text 0) sites.hash writer)
    (store : HashOp.WriteCode (loadLinked e.text 0) sites.hash)
    (write : StepWriter e lengths storage writer)
    (services : InstalledServices e svc)
    (model : HashEffects svc.context effects)
    (family : b.toNat/16 = 1)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b args rest s w t r m (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 1 pos args rest s t m) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b args (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  obtain ⟨width, tags, fields⟩ := hashFields initial.fields family
  obtain ⟨_, _, _, caller, abi, frame, slots, size, returned⟩ :=
    handler.hashVectorRead layout select header segments family fields paid before initial ready
  have input := fields []
  rw [List.append_nil, List.append_nil] at input
  rw [model.run _ _ _ _ width tags (dispatchState st) family input paid.data.2.clean,
    hashResult.vector]
  have entered := handler.vectorPrepare layout length fee code services caller abi frame slots
    size returned
  exact handler.vectorDone layout code store write (hashWidth input) entered

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
