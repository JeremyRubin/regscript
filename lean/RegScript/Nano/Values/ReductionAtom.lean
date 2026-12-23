import RegScript.Nano.Values.ReductionCompute
import RegScript.Nano.Values.DigitsAtom
import RegScript.Nano.Mounted.Equal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkFields
private abbrev cs := RawSpend.cells

theorem reductionAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h x y flags : UInt8) (pc len w ifs offset : Nat)
    (family : h.toNat/16=10) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [x,y,flags])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [x,y,flags] st) := by
  let area := fieldArea s cs extra
  let p := PresentedExecution.ports s cs extra
  let rows := inputs area
  let a := rows.inside left
  let b := rows.inside right
  let first := {st with code:=[]}
  have begun := framedCode i refs os f st old []
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have rawX : octet f ((ports s extra).bytes (pc+1))=x := wire 1 (by simp)
  have rawY : octet f ((ports s extra).bytes (pc+2))=y := wire 2 (by simp)
  have rawF : octet f ((ports s extra).bytes (pc+3))=flags := wire 3 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),show w=4 from size,
    WalkReduction.reductionSource host os offset h x y flags st family old.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,family]
  change Option.Rel _ (eval (WalkReduction.plan (ports s extra).bytes p.store area (reductionArea s cs extra) (by decide) p.fee h pc 4) f) _
  rw [WalkReduction.plan,if_pos rfl,
    TapeInvocation.selectWord _ 255 x.toNat _ f (congrArg UInt8.toNat rawX) (by have := x.toNat_lt;omega),
    TapeInvocation.selectWord _ 255 y.toNat _ f (congrArg UInt8.toNat rawY) (by have := y.toNat_lt;omega),
    TapeInvocation.selectWord _ 255 flags.toNat _ f (congrArg UInt8.toNat rawF) (by have := flags.toNat_lt;omega)]
  simp only [Nat.toUInt8,UInt8.ofNat_toNat]
  rw [WalkValue.source_bind]
  have temps : Temporary s extra rows := (fieldTemporary s extra).inside _
  have atA := temps.inside left
  have atB := temps.inside right
  apply fieldBind _ _ (atA.operand i regions refs os f first x begun pos)
  rintro g ⟨av,t⟩ got ⟨captureA,held,bill,stable,keep⟩
  have small := (sourceResult first old.1.fits os.head? x av t got).1
  unfold WalkReduction.second
  by_cases bc : flags.toNat < 128
  · rw [if_pos bc,if_pos bc]
    exact WalkReduction.compute_eq i regions refs os g t held _ y flags av [] captureA small (fun no => False.elim (no bc))
  rw [if_neg bc,if_neg bc,WalkValue.source_bind]
  have atG := operandPosition s extra a f bill g pos stable keep atA.store
    (fun j n h => atA.outside _ (PresentedWalk.controlField_extension s 64 cs (workspace extra) j n h))
  apply fieldBind _ _ (atB.operand i regions refs os g t y held atG)
  rintro z ⟨bv,u⟩ gotB ⟨captureB,last,paid,charged,preserved⟩
  have sep : before a b := embedding_before rows left right (by
    intro j;simp [WalkFields.left,WalkFields.right,Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt])
  have retained : a.get z=a.get g := (funext fun j => preserved _ (sep j)).trans (atA.meter charged)
  have av_ : valueOf a z=av := by unfold valueOf;rw [retained];exact captureA
  exact WalkReduction.compute_eq i regions refs os z u last _ y flags av bv av_ small
    (fun _ => ⟨captureB,(sourceResult t held.1.fits os.head? y bv u gotB).1⟩)

end RegScript.NanoBase.MountedTrace
