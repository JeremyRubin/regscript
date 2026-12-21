import RegScript.Nano.Curve.Explicit
import RegScript.Nano.Meter.MeterViews

set_option maxRecDepth 8192
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace OperandFrame CandidateProbe ControlBranch TapeWalk

private theorem fieldsAt (wire : UlebSelect.BytePins m) (pc w : Nat) (f : Frame m) (fields : Bytes)
    (extent : fields.length=6*w) (pins : ∀ j (in_ : j<fields.length),octet f (wire (pc+3+j))=fields[j]) :
    WalkCurve.fieldsAt wire pc w f=fields := by
  apply List.ext_getElem (by simp [WalkCurve.fieldsAt,extent]);intro i _ hi
  simp only [WalkCurve.fieldsAt,List.getElem_map,List.getElem_range];exact pins i hi

theorem explicitCurveAtom (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (i : Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (domain : host.domain=VM.validDomain) (h b : UInt8) (fields : Bytes)
    (pos : 0<b.toNat) (fit : b.toNat≤66) (extent : fields.length=6*b.toNat) (pc len count depth offset : Nat)
    (defs : Bool) (call : Call (TransactionArm.M (shape tx) s)) (fam : h.toNat/16=11)
    (token : reader i pc len refs.length=.atom count (.ordinary h (35::b::fields)))
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (TransactionArm.span (shape tx))))
    (safe : BorrowedSafe i) :
    let t := shape tx
    let ext := TransactionArm.extra t
    let arm := PresentedWalk.arms s 64 cells (TransactionArm.span t) (by decide) (PresentedExecution.handlers s cells ext (handlers t s))
    Option.Rel (holds i refs os) (eval (atom (ports s ext) arm defs call pc count refs depth) f)
      (ReleaseMachine.ordinary host os offset h (35::b::fields) st) := by
  dsimp only
  let t := shape tx;let extra := TransactionArm.extra t;let span := TransactionArm.span t
  let c := curveState t s;let w := b.toNat;let code := (ports s extra).bytes
  let init := {st with code:=[]}
  let fuel := WalkCurve.cost w
  obtain ⟨width,bytes⟩ := ordinaryPins i refs os f st old token
  have size : count=3+6*w := by simp only [List.length_cons,extent] at width;dsimp [w];omega
  have hd : octet f (code pc)=h := by exact bytes 0 (by simp)
  have op : octet f (code (pc+1))=35 := bytes 1 (by simp)
  have bval : octet f (code (pc+2))=b := bytes 2 (by simp)
  have fields_ : WalkCurve.fieldsAt code pc w f=fields := by
    refine fieldsAt code pc w f fields extent ?_
    intro k hk
    have read := bytes (k+3) (by simp only [List.length_cons];omega)
    simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 3] using read
  let ext := PresentedExecution.extension s cells extra
  let sc := PresentedWalk.scanned s 64 cells span
  have apart : before sc c := outside_embedding ext _ sc (outside_embedding _ _ sc (PresentedWalk.scanned_extension s 64 cells span))
  have outside (j k) : c.localPin (code (pc+3+j) k)=none := apart ((PresentedWalk.wire s (pc+3+j)) k)
  rw [rawExtensionRoute s t defs call pc count refs depth f h 35 fam (.inr (.inl rfl)) hd op,
    curveRoute t s h 35 pc count f fam (.inl rfl) op,if_pos rfl,size,
    WalkCurve.explicitLoad _ _ _ _ _ b pos fit bval outside,WalkCurve.explicitSource _ _ _ _ _ _ _ fam pos fit extent domain]
  have charged := charge i safe refs os f init (framedCode i refs os f st old []) fuel 0 (WalkCurve.cost_bound w fit)
  change Option.Rel _ ((run (PresentedWalk.cost s 64 cells span fuel 0) f).bind _) ((WalkMeter.chargeState init fuel 0).bind _)
  rw [costBody]
  apply thenStep charged
  intro g x ran _ held
  have stable := MeterViews.stable s 64 cells span fuel 0 f g ran
  have seen : WalkCurve.fieldsAt code pc w g=fields := by
    refine Eq.trans ?_ fields_
    apply List.map_congr_left
    intro j _
    exact congrArg UInt8.ofBitVec (congrArg bits (funext fun k => congrFun (MeterViews.scanned stable) ((PresentedWalk.wire s (pc+3+j)) k)))
  rw [seen]
  cases accepted : VM.validDomain w fields with
  | false => exact .none
  | true =>
    apply Option.Rel.some
    apply curveChange s tx idx refs os g _ x _ i ctx held.1 _ _ borrow
    · rw [←seen];exact WalkCurve.putExplicit c code (pc+3) w fit pos g
    · exact WalkCurve.saved_outside c code (pc+3) w fit g

end RegScript.NanoBase.RawSpend
