import RegScript.Nano.Values.ProgramSlice
import RegScript.Nano.Values.SliceSource
import RegScript.Nano.Values.FieldCharge
import RegScript.Nano.Mounted.Depth

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement WalkFields
private abbrev cs := RawSpend.cells

private theorem ordinalSelect (flag : Fin m) (pins : Fin 64 → Fin m) (f : Frame m) (ord : Option Nat)
    (spec : ReleaseSliceFields.Fields) (take_ : Nat → Plan m) (next : Nat → Option β)
    (observed : (if f flag then some (TapeInvocation.readWord f pins) else none)=ord)
    (bound : ∀ n,ord=some n → n<256)
    (run_ : ∀ n,Option.Rel r (eval (take_ n) f) (next (spec.start+n*spec.length))) :
    Option.Rel r (eval (if spec.indexed then .branch flag (.word pins 255 take_) WalkValue.fail else take_ 0) f)
      ((spec.offset ord).bind next) := by
  by_cases enabled : spec.indexed=true
  · simp only [if_pos enabled,ReleaseSliceFields.Fields.offset,eval]
    cases h : f flag with
    | false =>
      simp only [h,Bool.false_eq_true,if_false] at observed ⊢
      rw [←observed];exact .none
    | true =>
      simp only [h,if_true] at observed ⊢
      have fits : TapeInvocation.readWord f pins≤255 := Nat.le_of_lt_succ (bound _ observed.symm)
      rw [←observed]
      simp only [bind,pure,Option.bind_some,TapeInvocation.readWord] at *
      rw [if_pos fits];exact run_ _
  · simp only [if_neg enabled,ReleaseSliceFields.Fields.offset,pure,Option.bind_some]
    simpa only [Nat.zero_mul,Nat.add_zero] using run_ 0

theorem sliceValue (i : Input s extra) (regions : BorrowedRegions i) (e : ReleaseHost.Envelope)
    (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (input : DirectoryMachine.Input (MountedScan.registers s i.admission) (e.program.map UInt8.toFin))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pos : Positioned (ports s extra) origin pc len os f) (dst : Fin 16) (spec : ReleaseSliceFields.Fields)
    (shape : spec.program=true → spec.width=spec.length) :
    let p := PresentedExecution.ports s cs extra
    let program := programSlice p (by decide) (programSize s extra) (PresentedDirectory.capacity s)
    Option.Rel (holds i refs os)
      (eval (WalkFields.slice p.store (fieldArea s cs extra) (by decide) p.fee program dst spec) f)
      (sliceResult e.program spec os.head? dst.val st) := by
  dsimp only
  unfold WalkFields.slice sliceResult
  apply ordinalSelect _ _ f os.head? spec _ _ pos.ordinal
  · intro n has
    cases old.2.1 with
    | nil => contradiction
    | cons _ _ room _ _ => cases has;exact room
  intro n
  by_cases good : 0 < spec.width ∧ spec.width ≤ 520
  · simp only [if_pos good,guard,bind,pure,Option.bind_some,eval]
    have cost : VM.units spec.width<2^32 := by unfold VM.units;omega
    apply fieldBind _ _ (fieldCharge i regions.meter refs os f {st with code:=[]}
      (framedCode i refs os f st old []) (VM.units spec.width) cost)
    rintro g paid charge ⟨held,stable⟩
    have empty : paid.code=[] := by
      unfold WalkMeter.chargeState at charge
      split at charge <;> simp_all only [Option.some.injEq,reduceCtorEq]
      subst paid;rfl
    cases mode : spec.program with
    | true =>
      have small : spec.length≤520 := (shape mode) ▸ good.2
      have hit := programRead i regions e auth input refs os g paid held empty
        dst (spec.start+n*spec.length) spec.length small
      simp only [if_true,failure]
      split <;> split at hit <;> first | contradiction | exact hit
    | false =>
      by_cases cap : spec.width ≤ 255
      · simp only [Bool.false_eq_true,if_false,if_pos cap,Option.bind_some]
        let area := fieldArea s cs extra
        let row := (inputs area).inside left
        have tmp : Temporary s extra row := ((fieldTemporary s extra).inside (Product.left (Width+Width) Width)).inside left
        rw [WalkValue.source_bind]
        apply fieldBind _ _ (tmp.operand i regions refs os g paid spec.selector held (MeterViews.positioned stable pos))
        rintro z ⟨x,t⟩ got ⟨selected,kept,_⟩
        obtain ⟨fit,unchanged⟩ := sourceResult paid held.1.fits os.head? spec.selector x t got
        erw [TapeInvocation.selectWord _ 520 x.length _ z ((value_length row z).trans (congrArg List.length selected)) fit]
        let unit := if spec.bytes then 8 else 1
        let off := (spec.start+n*spec.length)*unit
        let bits := spec.length*unit
        by_cases valid : bits≤8*spec.width ∧ off+bits≤8*x.length
        · have encoded := sliced_eq ((inputs area).get z) x.length off bits spec.width
            (congrArg List.length (show valueOf left ((inputs area).get z)=x from selected)) fit valid.2 good.2
          rw [show valueOf left ((inputs area).get z)=x from selected] at encoded
          have done_ : t.code=[] := by rw [unchanged];exact empty
          dsimp only [bits,off,unit] at valid
          simp only [ReleaseMachine.sliceOut,guard,bind,pure,good.1,true_and,if_pos valid,Option.bind_some,
            Bool.false_eq_true,if_false,finishWrite _ _ _ done_]
          exact fieldEmit i regions refs os z t kept _ _ _ encoded (by simpa [VM.bigEndian] using good.2)
        · dsimp only [bits,off,unit] at valid
          simp only [ReleaseMachine.sliceOut,guard,bind,good.1,true_and,if_neg valid]
          exact .none
      · simp only [Bool.false_eq_true,if_false,if_neg cap];exact .none
  · simp only [if_neg good,guard];exact .none

end RegScript.NanoBase.MountedTrace
