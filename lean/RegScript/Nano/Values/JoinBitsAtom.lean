import RegScript.Nano.Values.JoinSource
import RegScript.Nano.Values.DigitsAtom
import RegScript.Nano.Mounted.Equal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkFields
private abbrev cs := RawSpend.cells

theorem joinBitsAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h x y shift out : UInt8) (pc len w ifs offset : Nat)
    (family : h.toNat/16=4) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [x,y,shift,out])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [x,y,shift,out] st) := by
  let area := fieldArea s cs extra
  let p := PresentedExecution.ports s cs extra
  let rows := inputs area
  let a := rows.inside left
  let b := rows.inside right
  let first := {st with code:=[y,shift,out]}
  have begun := framedCode i refs os f st old [y,shift,out]
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have rawX : octet f ((ports s extra).bytes (pc+1))=x := wire 1 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),show w=5 from size,
    joinSource host os offset h x y shift out st family old.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,family]
  change Option.Rel _ (eval (WalkFields.joinBits p.store area (by decide) p.fee (ports s extra).bytes (h.toNat%16) pc) f) _
  rw [WalkFields.joinBits,TapeInvocation.selectWord _ 255 x.toNat _ f (congrArg UInt8.toNat rawX) (by have := x.toNat_lt;omega),WalkValue.source_bind]
  have temps : Temporary s extra rows := (fieldTemporary s extra).inside _
  have atA := temps.inside left
  have atB := temps.inside right
  apply fieldBind _ _ (atA.operand i regions refs os f first x begun pos)
  rintro g ⟨av,t⟩ _ ⟨captureA,held,bill,stable,keep⟩
  have atG := operandPosition s extra a f bill g pos stable keep atA.store
    (fun j n h => atA.outside _ (PresentedWalk.controlField_extension s 64 cs (workspace extra) j n h))
  have rawY : octet g ((ports s extra).bytes (pc+2))=y := (ordinaryPins i refs os g t held tok).2 2 (by simp)
  rw [TapeInvocation.selectWord _ 255 y.toNat _ g (congrArg UInt8.toNat rawY) (by have := y.toNat_lt;omega),WalkValue.source_bind]
  apply fieldBind _ _ (atB.operand i regions refs os g {t with code:=[shift,out]} y (framedCode i refs os g t held _) atG)
  rintro z ⟨bv,u⟩ _ ⟨captureB,last,paid,charged,preserved⟩
  have sep : before a b := embedding_before rows left right (by
    intro j;simp [WalkFields.left,WalkFields.right,Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt])
  have retained : a.get z=a.get g := (funext fun j => preserved _ (sep j)).trans (atA.meter charged)
  have av_ : valueOf a z=av := by unfold valueOf;rw [retained];exact captureA
  have bv_ : valueOf b z=bv := captureB
  obtain ⟨_,raw⟩ := ordinaryPins i refs os z u last tok
  have sh : octet z ((ports s extra).bytes (pc+3))=shift := raw 3 (by simp)
  have length : octet z ((ports s extra).bytes (pc+4))=out := raw 4 (by simp)
  erw [cappedWord _ 8 av.length _ z ((value_length a z).trans (congrArg List.length av_))]
  by_cases a8 : av.length≤8
  · rw [if_pos a8,cappedWord _ 8 bv.length _ z ((value_length b z).trans (congrArg List.length bv_))]
    by_cases b8 : bv.length≤8
    · rw [if_pos b8,cappedWord _ 64 shift.toNat _ z (congrArg UInt8.toNat sh)]
      by_cases high : shift.toNat≤64
      · rw [if_pos high,cappedWord _ 8 out.toNat _ z (congrArg UInt8.toNat length)]
        by_cases small : out.toNat≤8
        · rw [if_pos small]
          by_cases zero : out.toNat=0
          · simp [zero,joinResult,WalkValue.fail,eval,run]
          · rw [if_neg zero]
            have va : valueOf left (rows.get z)=av := av_
            have vb : valueOf right (rows.get z)=bv := bv_
            erw [zeroAbove_eq rows left z av.length _ _ (congrArg List.length va) (by omega),va]
            by_cases upper : VM.unsigned av<2^(8*out.toNat-shift.toNat)
            · rw [if_pos upper,zeroAbove_eq rows right z bv.length _ _ (congrArg List.length vb) (by omega),vb]
              by_cases lower : VM.unsigned bv<2^(min shift.toNat (8*out.toNat))
              · rw [if_pos lower]
                let v := VM.bigEndian (VM.unsigned av*2^shift.toNat+VM.unsigned bv) out.toNat
                have lo : VM.unsigned bv<2^shift.toNat := ((joinBounds _ _ _ _).mp ⟨upper,lower⟩).1
                have output := joined_eq (rows.get z) av.length bv.length shift.toNat out.toNat
                  (congrArg List.length va) (congrArg List.length vb) (by omega) (by omega) (by omega) (vb ▸ lo)
                rw [va,vb] at output
                simp only [joinResult,a8,b8,high,small,show 0<out.toNat by omega,upper,lower,and_self,if_true,Option.bind_some]
                exact fieldEmit i regions refs os z {u with code:=[]} (framedCode i refs os z u last []) _ _ v output (by simp [v,VM.bigEndian];omega)
              · simp [lower,joinResult]
            · simp [upper,joinResult]
        · simp [small,joinResult]
      · simp [high,joinResult]
    · simp [b8,joinResult]
  · simp [a8,joinResult]

end RegScript.NanoBase.MountedTrace
