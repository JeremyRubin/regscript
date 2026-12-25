import WalkExecAllCurveState
import ExecPolicyCurveExplicitMemory
import ExecPolicyCurveExplicitReturn

/-! Named ids have no descriptor and incur no charge beyond dispatch.
  An explicit descriptor remains in the program after returning from
  the service. Both paths resume the same instruction driver. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ReleaseBatch ReleaseControl Verifier CSource.Charge PolicyOp.Curve

variable {e : Main} {k : Scope} {st : State} {s back : Cpu} {w t : Registers}
  {a z m r : RAM} {lengths storage slots pos cursor : Nat} {b id width : UInt8}
  {work : Work} {calls : UInt32} {fields rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {svc : Link.Services}

theorem BaseHandler.namedFinish
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([0,id] ++ rest) st s a z work calls cursor w)
    (view : ServiceView e svc st a)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (call : EffectCall e.v t e.start 35) (held : PolicyRead e.v m z)
    (valid : id = 0 ∨ id = 1)
    (answer : PolicyOp.Answer e.text e.domain back t (e.start+538) r true)
    (advanced : readLE r 8 (t 11+16) = pos+1+([0,id]++rest).length-rest.length)
    (tag : readLE r 4 (t 10+328) = id.toNat)
    (width : readLE r 4 (t 10+332) = if id = 0 then 32 else 66)
    (ptr : readLE r 8 (t 10+336) = 0) (size : readLE r 8 (t 10+344) = 0)
    (outside : ∀ i, (i < PolicyOp.base t+16 ∨ PolicyOp.base t+24 ≤ i) →
      (i < t 11+16 ∨ t 11+24 ≤ i) → (i < t 10+328 ∨ t 10+352 ≤ i) → r i = m i) :
    e.live (fun k pos wire st a => invariant e (Cells e lengths storage) k pos wire st a ∧
      ServiceView e svc st a) k (pos+1+2) rest
      {dispatchState st with curve := .named (if id = 0 then 0 else 1)} back := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.machine
  have := entry.high
  have := entry.room
  have := call.sp
  have := call.machine
  have := call.reader
  have := handler.space.room
  let h : RAM := fun i => if i < t 10+328 ∨ t 10+352 ≤ i then r i else m i
  have current : readLE h 8 (t 11+16) = pos+1+([0,id]++rest).length-rest.length :=
    (read_same _ _ (fun i lo hi => if_pos (by omega))).trans advanced
  have scratch : PolicyOp.Pair.Scratch t h m := by
    intro i area cursor
    unfold h
    split
    · exact outside i (by unfold PolicyOp.base at *; omega) cursor (by assumption)
    rfl
  have curve : Link.Curve e.domain r (t 10+328) (.named (if id = 0 then 0 else 1)) := by
    refine ⟨fun i lo hi => entry.mapped i (by omega) (by omega), by omega, ?_, ?_⟩
    · rcases valid with rfl | rfl <;> exact width
    rcases valid with rfl | rfl <;> exact ⟨tag, ptr, size⟩
  have safe : DescriptorSafe e r := by
    unfold DescriptorSafe
    rw [← call.machine, size]
    omega
  exact handler.curveFinish (args := [0,id]) (rest := rest) paid view caller call held
    (Nat.zero_le _) answer current scratch (.inl ⟨rfl, rfl⟩)
    (fun _ away => (if_pos away).symm) curve safe

theorem BaseHandler.explicitFinish
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (separate : AwayFromWorkspace e.workspace slots e.width (e.caller 11) e.program.length)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ((width::fields) ++ rest) st s a z work calls cursor w)
    (view : ServiceView e svc st a)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (call : EffectCall e.v t e.start 35) (held : PolicyRead e.v m z)
    (stack : PolicyOp.Stack e.domain t (e.start+538)) :
    let p := e.caller 11+e.dir.starts.1
    let len := pos+1+((width::fields)++rest).length
    let start := p+(len-(width::(fields++rest)).length)
    let h := paidFields t m p len width fields rest (Batch.unitCost work)
    PolicyInputs e.domain t m p len e.bytes.length (fields++rest) →
    (p+len ≤ t 10 ∨ t 10+360 ≤ p) →
    SourceOp.Borrow e.domain m start (width::fields) →
    1 ≤ width.toNat → width.toNat ≤ 66 → fields.length = 6*width.toNat →
    explicitFee width.toNat ≤ (dispatchState st).remaining →
    PolicyOp.Answer e.text e.domain back t (e.start+538)
      (installExplicit t h width start (fields.length+1)) true →
    e.live (fun k pos wire st a => invariant e (Cells e lengths storage) k pos wire st a ∧
      ServiceView e svc st a) k (pos+1+(width::fields).length) rest
      {dispatchState st with
        remaining := (dispatchState st).remaining-explicitFee width.toNat
        curve := .explicit width.toNat fields} back := by
  intro p len start h input safe span positive small count enough answer
  have entry := handler.ctrl.entry
  have := entry.machine
  have := entry.room
  have := call.machine
  have bound : (width::(fields++rest)).length ≤ len := Nat.le_add_left _ _
  have endPos : start+(fields.length+1) ≤ p+len := by
    unfold start
    simp only [List.length_cons, List.length_append] at bound ⊢
    omega
  have data : SourceOp.Borrow e.domain h start (width::fields) :=
    paidFields.descriptor stack input.input input.apart safe bound span
  have curve := installExplicit.view (v := t) (by omega)
    (fun i lo hi => entry.mapped i (by omega) (by omega))
    positive small count data (by omega)
  have current : readLE h 8 (t 11+16) = len-rest.length :=
    (paidFields.reader (width := width) (work := Batch.unitCost work) stack input.above
      input.below input.input input.apart safe).pos
  refine handler.curveFinish (args := width::fields) (rest := rest) paid view caller call held
    enough answer current (fieldRAM.keep stack) (.inr rfl) (fun _ away => installExplicit.keep _ away)
    curve ?_
  apply DescriptorSafe.program separate paid.data.2.backing handler.space.wire
    paid.op.state.outside.2
  have limit := paid.op.state.driver.bounds.2
  rw [Scope.afterByte paid.before.head] at limit
  change e.dir.starts.1+len ≤ e.program.length at limit
  obtain ⟨_, _, ptr, size⟩ := installExplicit.words t h width
    (show start+(fields.length+1) < 2^64 from data.room)
  rw [← call.machine, ptr, size]
  have base : e.caller 11 ≤ p := Nat.le_add_right _ _
  have last : p+len ≤ e.caller 11+e.program.length := by unfold p; omega
  have begin : p ≤ start := Nat.le_add_right _ _
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
