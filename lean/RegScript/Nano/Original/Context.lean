import RegScript.Nano.Original.Execution
import RegScript.Nano.Hashing.CryptoInit

namespace RegScript.NanoBase.MountedExecution
open MountedSeed PresentedExecution OperandFrame

/-- Authentication, scanning, directory installation and initial meter
writes preserve the original transaction and the initialized crypto
state through the first instruction, including early success. -/
theorem enter_extension (s : PresentedFrame.Shape) (extra : Nat) (f g : Frame (Machine s RawSpend.cells extra))
    (ran : enter s extra f=some g) :
    (PresentedExecution.extension s RawSpend.cells extra).get g=(PresentedExecution.extension s RawSpend.cells extra).get f := by
  obtain ⟨scanned,_,next⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨installed,fresh,seeded⟩ := Option.bind_eq_some_iff.mp next
  let w := workspace extra
  let ext := PresentedExecution.extension s RawSpend.cells extra
  have start := PresentedWalk.seedFrame_eq s 64 RawSpend.cells w installed
  have same := Option.some.inj (seeded.symm.trans start)
  rw [same]
  have seed := congrArg (fun v => (Product.right _ extra).get v) (PresentedWalk.seed_extension s 64 RawSpend.cells w installed)
  apply seed.trans ((PresentedExecution.fresh_extension s _ _ _ _ fresh).trans ?_)
  let scan := MountedSeed.scan s extra
  have apart : before ext scan := fun i => before_symm _ _ (PresentedWalk.scanned_extension s 64 RawSpend.cells w) ((Product.right _ extra).pin i)
  funext i; exact (show (scan.put f scanned) (ext.pin i)=f (ext.pin i) by simp [Layout.put,apart i])

end RegScript.NanoBase.MountedExecution
