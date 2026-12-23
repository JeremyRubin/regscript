import RegScript.Nano.Values.SliceRoute
import RegScript.Nano.Values.SliceSource
import RegScript.Nano.Values.FieldCharge
import RegScript.Nano.Mounted.Depth
import RegScript.Nano.Control.AtomBytes
import RegScript.Nano.Mounted.Equal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkFields
private abbrev cs := RawSpend.cells

private theorem ordinalSelect (flag : Fin m) (pins : Fin 64 → Fin m) (f : Frame m) (ord : Option Nat)
    (flags : UInt8) (take_ : Nat → Plan m) (next : Nat → Option β)
    (observed : (if f flag then some (TapeInvocation.readWord f pins) else none)=ord)
    (bound : ∀ n,ord=some n → n<256) (run_ : ∀ n,Option.Rel r (eval (take_ n) f) (next n)) :
    Option.Rel r (eval (if 64≤flags.toNat%128 then .branch flag (.word pins 255 take_) WalkValue.fail else take_ 0) f)
      ((iteration flags ord).bind next) := by
  by_cases enabled : 64≤flags.toNat%128
  · simp only [if_pos enabled,iteration,eval]
    cases h : f flag with
    | false =>
      simp only [h,Bool.false_eq_true,if_false] at observed ⊢
      rw [←observed];exact .none
    | true =>
      simp only [h,if_true] at observed ⊢
      have fits : TapeInvocation.readWord f pins≤255 := Nat.le_of_lt_succ (bound _ observed.symm)
      rw [←observed];change Option.Rel r (if TapeInvocation.readWord f pins≤255 then _ else none) (next _)
      rw [if_pos fits];exact run_ _
  · simp only [if_neg enabled,iteration,Option.bind_some];exact run_ 0

theorem sliceAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h flags start width out : UInt8) (pc len w ifs offset : Nat)
    (family : h.toNat/16=3) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [flags,start,width,out])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [flags,start,width,out] st) := by
  let area := fieldArea s cs extra
  let p := PresentedExecution.ports s cs extra
  let row := (inputs area).inside left
  let state := {st with code:=[start,width,out]}
  have begun := framedCode i refs os f st old [start,width,out]
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have tag : octet f ((ports s extra).bytes (pc+1))=flags := wire 1 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),show w=5 from size,
    sliceSource host os offset h flags start width out st family old.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,family]
  change Option.Rel _ (eval (WalkFields.slice p.store area (by decide) p.fee (ports s extra).bytes (h.toNat%16) pc) f) _
  rw [WalkFields.slice,TapeInvocation.selectWord _ 255 flags.toNat _ f (congrArg UInt8.toNat tag) (by have := flags.toNat_lt;omega),
      ←(sliceFlags flags).1,WalkValue.source_bind]
  have tmp : Temporary s extra row := ((fieldTemporary s extra).inside (Product.left (Width+Width) Width)).inside left
  apply fieldBind _ _ (tmp.operand i regions refs os f state (flags &&& 63) begun pos)
  rintro g ⟨x,t⟩ got ⟨selected,held,paid,stable,keep⟩
  have positioned := operandPosition s extra row f paid g pos stable keep tmp.store
    (fun j n b => tmp.outside _ (PresentedWalk.controlField_extension s 64 cs (workspace extra) j n b))
  have fit := (sourceResult state old.1.fits os.head? (flags &&& 63) x t got).1
  obtain ⟨_,bytes⟩ := ordinaryPins i refs os g t held tok
  have atStart : octet g ((ports s extra).bytes (pc+2))=start := bytes 2 (by simp)
  have atWidth : octet g ((ports s extra).bytes (pc+3))=width := bytes 3 (by simp)
  have atOut : octet g ((ports s extra).bytes (pc+4))=out := bytes 4 (by simp)
  erw [TapeInvocation.selectWord _ 520 x.length _ g ((value_length row g).trans (congrArg List.length selected)) fit,
    TapeInvocation.selectWord _ 255 start.toNat _ g (congrArg UInt8.toNat atStart) (by have := start.toNat_lt;omega),
    TapeInvocation.selectWord _ 255 width.toNat _ g (congrArg UInt8.toNat atWidth) (by have := width.toNat_lt;omega),
    TapeInvocation.selectWord _ 255 out.toNat _ g (congrArg UInt8.toNat atOut) (by have := out.toNat_lt;omega)]
  apply ordinalSelect _ _ g os.head? flags _ _ positioned.ordinal
  · intro n has
    cases old.2.1 with
    | nil => contradiction
    | cons _ _ room _ _ => cases has;exact room
  · intro n
    let unit := if 128≤flags.toNat then 8 else 1
    let off := (start.toNat+n*width.toNat)*unit
    let bits := width.toNat*unit
    let v := VM.bigEndian (VM.field (VM.unsigned x) (8*x.length) off bits) out.toNat
    by_cases valid : 0<out.toNat ∧ bits≤8*out.toNat ∧ off+bits≤8*x.length
    · dsimp only [bits,off,unit] at valid
      simp only [slicedResult,if_pos valid,Option.bind_some,eval]
      have cost : VM.units out.toNat<2^32 := by have := out.toNat_lt;unfold VM.units;omega
      apply fieldBind _ _ (fieldCharge i regions.meter refs os g {t with code:=[]} (framedCode i refs os g t held []) (VM.units out.toNat) cost)
      rintro z a _ ⟨afterFee,ledger⟩
      have val : valueOf row z=x := by unfold valueOf;rw [tmp.meter ledger];exact selected
      have val' : valueOf left ((inputs area).get z)=x := val
      have cap : out.toNat≤520 := by have := out.toNat_lt;omega
      have encoded := sliced_eq ((inputs area).get z) x.length off bits out.toNat (congrArg List.length val') fit valid.2.2 cap
      rw [val'] at encoded
      exact fieldEmit i regions refs os z a afterFee _ _ v encoded (by simpa [v,VM.bigEndian] using cap)
    · dsimp only [bits,off,unit] at valid
      simp only [slicedResult,if_neg valid,Option.bind_none];exact .none

end RegScript.NanoBase.MountedTrace
