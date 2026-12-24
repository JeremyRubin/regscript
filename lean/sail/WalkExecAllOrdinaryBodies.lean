import WalkExecAllOrdinarySteps
import WalkExecAllBank
import WalkExecAllBase
import WalkExecAllEffect
import WalkExecAllConstant

/-! Ordinary packed operations enter their linked bodies with the
  operand reader positioned after the kind byte. The scanner gives
  the route, including for instructions with destination 15. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl CSource.ReleaseFrame

variable {e : Main} {k : Scope} {pos : Nat} {b kind : UInt8} {ops rest : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {data : Payload}
  {byte policy slice product bank route base take reader : Nat} {l : BatchId.Site}

def PackedBody (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (route pc : Nat) (k : Scope) (pos : Nat) (b kind : UInt8)
    (ops rest : Bytes) :=
  ∀ {st s a z work calls cursor w m},
    Paid e (invariant e data) k pos b (kind::(ops ++ rest)) st s a z work calls cursor w →
    BeforeArgs e.v m a →
    PackedEntry e route pc k pos b kind (ops ++ rest) s w m (Batch.unitCost work) (calls+1) →
    Run (e.model (invariant e data) effects defs) s
      (effects.ordinary k.ids pos b (kind::ops) (dispatchState st))
      (e.live (invariant e data) k (pos+1+(kind::ops).length) rest)

structure OrdinaryBodies (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (basePC policyPC slicePC productPC : Nat) : Prop where
  base : ∀ {k pos b args rest}, handler b = 206 → BaseOperands b args rest →
    BaseStep e data effects defs basePC k pos b args rest
  constant : ∀ {k pos b args rest}, handler b = 78 → b.toNat / 16 = 2 →
    ReleaseConstantFields.frame (args ++ rest) = some (.op args rest) →
    ReleaseConstantFields.Shape args → ConstantBody e data effects defs policyPC k pos b args rest
  effect : ∀ {k pos b kind args rest}, handler b = 226 → Effect.handles b →
    ReleaseEffectFields.kind b = some kind → b ≠ 0x52 → ¬ IsReserved b →
    ReleaseEffectFields.frame kind (args ++ rest) = some (.op args rest) →
    EffectBody e data effects defs policyPC k pos b kind args rest
  slice : ∀ {k pos b kind form ops rest}, handler b = 270 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 286 → ReleaseSliceFields.policyForm kind = some form →
    ReleaseSliceFields.frame form [kind] (ops ++ rest) = some (.op (kind::ops) rest) →
    PackedBody e data effects defs 286 slicePC k pos b kind ops rest
  product : ∀ {k pos b kind ops rest}, handler b = 270 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 454 → ReleaseProduct.handles kind = true →
    (kind::ops).length = ReleaseProduct.width kind →
    PackedBody e data effects defs 454 productPC k pos b kind ops rest
  policy : ∀ {k pos b kind ops rest}, handler b = 270 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 564 → kind ≠ 0x15 →
    ops.length = (scanPolicyFormat kind).toNat →
    PackedBody e data effects defs 564 policyPC k pos b kind ops rest

private theorem PackedBody.step
    (body : PackedBody e data effects defs route (packedHandler policy slice product bank route)
      k pos b kind ops rest)
    (address : e.addr = 0x1b078)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (family : b.toNat / 16 = 11) (target : PackedPolicy.target kind = route)
    (live : route ≠ 545) (ordinary : route ≠ 528) :
    OrdinaryStep e data effects defs k pos b (kind::ops) rest := by
  intro st s a z work calls cursor w paid
  obtain ⟨m, writes, hit⟩ := paid.enterPacked address packed entry space family target live
    (fun eq => (ordinary eq).elim)
  exact body paid writes hit

theorem OrdinaryBodies.other
    (bodies : OrdinaryBodies e data effects defs base policy slice product)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (dispatch : BaseDispatch e.text e.bytes e.addr e.start base)
    (constant : ConstantCode e.text e.start policy) (room : 1728 ≤ e.v 2)
    (address : e.addr = 0x1b078)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    OrdinaryOther e data effects defs := by
  constructor
  · intro k pos b args rest go fields
    exact BaseStep.paid (bodies.base go fields) dispatch entry room go fields
  · intro k pos b args rest go family read shape
    exact ConstantBody.step (bodies.constant go family read shape) constant entry space go family shape
  · intro k pos b kind args rest go family assigned verify reserved read
    exact EffectBody.step (bodies.effect go family assigned verify reserved read)
      control entry space family assigned
  · intro k pos b kind form ops rest go family target tag read
    exact PackedBody.step (bodies.slice go family target tag read) address packed entry space
      family target (by decide) (by decide)
  · intro k pos b kind ops rest go family target product width
    exact PackedBody.step (bodies.product go family target product width) address packed entry space
      family target (by decide) (by decide)
  · intro k pos b kind ops rest go family target other width
    exact PackedBody.step (bodies.policy go family target other width) address packed entry space
      family target (by decide) (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
