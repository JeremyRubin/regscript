import RegScript.Nano.Values.SumRun
import RegScript.Nano.Values.SumPublish
import RegScript.Nano.Values.DigitsAtom

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk
private abbrev cs := RawSpend.cells

theorem sumAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h sel pivot out : UInt8) (pc len w ifs offset : Nat)
    (family : h.toNat/16=10) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [sel,pivot,out])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [sel,pivot,out] st) := by
  let area := sumArea s cs extra
  let p := PresentedExecution.ports s cs extra
  let row := p.scratch
  let start := {st with code:=[pivot,out]}
  have begun := framedCode i refs os f st old [pivot,out]
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have tag : octet f (p.source.pin ∘ p.code (pc+1))=sel := wire 1 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head (by omega),show w=4 from size,WalkSum.sumSource host os offset h sel pivot out st family old.1.fits]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,WalkFields.plan,family]
  change Option.Rel _ (eval (WalkSum.plan p.source p.code p.store row area (by decide) p.fee h pc 4) f) _
  rw [WalkSum.plan,if_pos rfl,TapeInvocation.selectWord _ 255 sel.toNat _ f (congrArg UInt8.toNat tag) (by have := sel.toNat_lt;omega),
      WalkValue.source_bind]
  have tmp : Temporary s extra row := (fieldTemporary s extra).inside _
  apply fieldBind _ _ (tmp.operand i regions refs os f start sel begun pos)
  rintro g ⟨x,t⟩ _ ⟨selected,held,_⟩
  obtain ⟨_,bytes⟩ := ordinaryPins i refs os g t held tok
  have width : octet g (p.source.pin ∘ p.code (pc+3))=out := bytes 3 (by simp)
  erw [cappedWord _ 64 x.length _ g ((value_length row g).trans (congrArg List.length selected))]
  by_cases small : x.length≤64
  · rw [if_pos small,if_pos small,cappedWord _ 8 out.toNat _ g (congrArg UInt8.toNat width)]
    by_cases narrow : out.toNat≤8
    · rw [if_pos narrow]
      let finish_ := WalkSum.finish p.store row area (by decide) (h.toNat%16) out.toNat
      let prepared := (WalkBank.setWord (WalkSum.sum area) 0).seq (p.source.load (WalkSum.pivot area) (fun j => .pin (p.code (pc+2) j)) (List.finRange 8))
      change Option.Rel _ (((run (p.fee x.length) g).bind (run prepared)).bind (eval ((List.range x.length).foldr (WalkSum.one row area) finish_))) _
      rw [Option.bind_assoc]
      let current := {t with code:=[]}
      have paid := fieldCharge i regions.meter refs os g current (framedCode i refs os g t held []) x.length (by omega)
      apply fieldBind _ _ paid
      rintro z a _ ⟨debited,stable⟩
      obtain ⟨_,now⟩ := ordinaryPins i refs os z a debited tok
      have piv : octet (p.source.get z) (p.code (pc+2))=pivot := now 2 (by simp)
      have value : valueOf row z=x := by unfold valueOf;rw [tmp.meter stable];exact selected
      have local_ := sumTemporary s extra
      have apart : before row area := fun j => WalkSum.fieldSumSeparate s extra ((Product.right _ Width).pin j)
      have clean : before p.source area := local_.outside _ (PresentedWalk.scanned_extension s 64 cs (workspace extra))
      obtain ⟨v,ran,total,keep⟩ := WalkSum.accumulate p.source (p.code (pc+2)) row area apart clean z x pivot value small piv
      change Option.Rel _ ((run prepared z).bind (eval ((List.range x.length).foldr (WalkSum.one row area) finish_))) _
      rw [ran]
      exact WalkSum.finish_eq i regions refs os v a (local_.holds i regions refs os z v a debited keep) _ _ _ narrow total
    · rw [if_neg narrow]
      simp only [CSource.ReleaseFieldOps.fixed,narrow,and_false,false_and,if_false,Option.bind_none]
      cases WalkMeter.chargeState {t with code:=[]} x.length 0 <;> exact .none
  · rw [if_neg small,if_neg small];exact .none

end RegScript.NanoBase.MountedTrace
