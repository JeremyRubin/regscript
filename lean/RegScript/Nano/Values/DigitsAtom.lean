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
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h hi lo off : UInt8) (pc len w ifs offset : Nat)
    (family : h.toNat/16=9) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [hi,lo,off])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [hi,lo,off] st) := by
  let area := fieldArea s cs extra
  let p := PresentedExecution.ports s cs extra
  let row := (inputs area).inside left
  let fields := ReleaseDigitFields.decode hi lo
  let sel := fields.source
  let bits := fields.width
  let count := fields.count
  have countOK : count ≤ 64 := (ReleaseDigitFields.bounds hi lo).2.2.1
  have widthOK : bits.toNat ≤ 8 := (ReleaseDigitFields.bounds hi lo).2.2.2.2
  let start := {st with code:=[]}
  have begun := framedCode i refs os f st old []
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have high : octet f ((ports s extra).bytes (pc+1))=hi := wire 1 (by simp)
  have low : octet f ((ports s extra).bytes (pc+2))=lo := wire 2 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),show w=4 from size,
    digitsSource host os offset h hi lo off st family old.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,family]
  change Option.Rel _ (eval (splitDigits p.store area (by decide) p.fee (ports s extra).bytes (h.toNat%16) pc) f) _
  rw [splitDigits,
      TapeInvocation.selectWord _ 255 hi.toNat _ f (congrArg UInt8.toNat high) (by have := hi.toNat_lt;omega),
      TapeInvocation.selectWord _ 255 lo.toNat _ f (congrArg UInt8.toNat low) (by have := lo.toNat_lt;omega)]
  simp only [Nat.toUInt8,UInt8.ofNat_toNat]
  rw [WalkValue.source_bind]
  have tmp : Temporary s extra row := ((fieldTemporary s extra).inside (Product.left (Width+Width) Width)).inside left
  apply fieldBind _ _ (tmp.operand i regions refs os f start sel begun pos)
  rintro g ⟨x,t⟩ got ⟨selected,held,_⟩
  have fit := (sourceResult start old.1.fits os.head? sel x t got).1
  obtain ⟨_,bytes⟩ := ordinaryPins i refs os g t held tok
  have atOff : octet g ((ports s extra).bytes (pc+3))=off := bytes 3 (by simp)
  erw [TapeInvocation.selectWord _ 520 x.length _ g ((value_length row g).trans (congrArg List.length selected)) fit,
    TapeInvocation.selectWord _ 255 off.toNat _ g (congrArg UInt8.toNat atOff) (by have := off.toNat_lt;omega)]
  by_cases valid : off.toNat+bits.toNat*count≤8*x.length
  · rw [if_pos valid,if_pos valid]
    simp only [eval]
    let current := {t with code:=[]}
    have charge := fieldCharge i regions.meter refs os g current (framedCode i refs os g t held []) count (by omega)
    apply fieldBind _ _ charge
    rintro z a _ ⟨afterFee,stable⟩
    have val : valueOf row z=x := by unfold valueOf;rw [tmp.meter stable];exact selected
    have val' : valueOf left ((inputs area).get z)=x := val
    let output := splitValue x off.toNat bits.toNat count
    have bytes_ : (fun j => (digits x.length off.toNat bits.toNat count j).read ((inputs area).get z))=BankProgram.encodeValue 520 output := by
      have certified := digits_eq ((inputs area).get z) x.length off.toNat bits.toNat count
        (congrArg List.length val') fit valid (by omega)
      rw [val'] at certified
      simpa only [output,splitValue,Nat.mul_comm] using certified
    exact fieldEmit i regions refs os z a afterFee _ _ output bytes_ (by simp [output,splitValue];omega)
  · rw [if_neg valid,if_neg valid]
    exact .none

end RegScript.NanoBase.MountedTrace
