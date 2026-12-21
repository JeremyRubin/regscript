import RegScript.Nano.Values.FieldCharge
import RegScript.Nano.Values.FieldDigits
import RegScript.Nano.Values.DigitsSource
import RegScript.Nano.Mounted.Depth
import RegScript.Nano.Control.AtomBytes

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkFields
private abbrev cs := RawSpend.cells

theorem cappedWord (pins : Fin w → Fin m) (cap n : Nat) (next : Nat → Plan m) (f : Frame m)
    (value : TapeInvocation.readWord f pins=n) :
    eval (.word pins cap next) f=if n≤cap then eval (next n) f else none := by
  change (if TapeInvocation.readWord f pins≤cap then eval (next (TapeInvocation.readWord f pins)) f else none)=_
  rw [value]

theorem digitsAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h sel off bits count : UInt8) (pc len w ifs offset : Nat)
    (family : h.toNat/16=9) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [sel,off,bits,count])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [sel,off,bits,count] st) := by
  let area := fieldArea s cs extra
  let p := PresentedExecution.ports s cs extra
  let row := (inputs area).inside left
  let start := {st with code:=[off,bits,count]}
  have begun := framedCode i refs os f st old [off,bits,count]
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have tag : octet f ((ports s extra).bytes (pc+1))=sel := wire 1 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),show w=5 from size,
    digitsSource host os offset h sel off bits count st family old.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,family]
  change Option.Rel _ (eval (splitDigits p.store area (by decide) p.fee (ports s extra).bytes (h.toNat%16) pc) f) _
  rw [splitDigits,TapeInvocation.selectWord _ 255 sel.toNat _ f (congrArg UInt8.toNat tag) (by have := sel.toNat_lt;omega),
      WalkValue.source_bind]
  have tmp : Temporary s extra row := ((fieldTemporary s extra).inside (Product.left (Width+Width) Width)).inside left
  apply fieldBind _ _ (tmp.operand i regions refs os f start sel begun pos)
  rintro g ⟨x,t⟩ got ⟨selected,held,_⟩
  have fit := (sourceResult start old.1.fits os.head? sel x t got).1
  obtain ⟨_,bytes⟩ := ordinaryPins i refs os g t held tok
  have atOff : octet g ((ports s extra).bytes (pc+2))=off := bytes 2 (by simp)
  have atWidth : octet g ((ports s extra).bytes (pc+3))=bits := bytes 3 (by simp)
  have atCount : octet g ((ports s extra).bytes (pc+4))=count := bytes 4 (by simp)
  erw [TapeInvocation.selectWord _ 520 x.length _ g ((value_length row g).trans (congrArg List.length selected)) fit,
    TapeInvocation.selectWord _ 255 off.toNat _ g (congrArg UInt8.toNat atOff) (by have := off.toNat_lt;omega),
    cappedWord _ 8 bits.toNat _ g (congrArg UInt8.toNat atWidth)]
  by_cases widthOK : bits.toNat≤8
  · rw [if_pos widthOK,cappedWord _ 64 count.toNat _ g (congrArg UInt8.toNat atCount)]
    by_cases countOK : count.toNat≤64
    · rw [if_pos countOK]
      by_cases valid : 0<bits.toNat ∧ 0<count.toNat ∧ off.toNat+bits.toNat*count.toNat≤8*x.length
      · simp only [widthOK,countOK,and_true,valid,if_true,eval]
        let current := {t with code:=[]}
        have charge := fieldCharge i regions.meter refs os g current (framedCode i refs os g t held []) count.toNat (by omega)
        apply fieldBind _ _ charge
        rintro z a _ ⟨afterFee,stable⟩
        have val : valueOf row z=x := by unfold valueOf;rw [tmp.meter stable];exact selected
        have val' : valueOf left ((inputs area).get z)=x := val
        let output := splitValue x off.toNat bits.toNat count.toNat
        have bytes_ : (fun j => (digits x.length off.toNat bits.toNat count.toNat j).read ((inputs area).get z))=BankProgram.encodeValue 520 output := by
          have certified := digits_eq ((inputs area).get z) x.length off.toNat bits.toNat count.toNat
            (congrArg List.length val') fit valid.2.2 (by omega)
          rw [val'] at certified
          simpa only [output,splitValue,Nat.mul_comm] using certified
        exact fieldEmit i regions refs os z a afterFee _ _ output bytes_ (by simp [output,splitValue];omega)
      · simp only [widthOK,countOK,true_and,if_neg valid];exact .none
    · simp only [countOK,if_false,false_and,and_false];exact .none
  · simp only [widthOK,if_false,false_and,and_false];exact .none

end RegScript.NanoBase.MountedTrace
