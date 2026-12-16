import RegScript.NanoAltPopStage

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe TapeRefinement TapeWalk ControlBranch PresentedExecution ReleaseMachine
private abbrev cs := RawSpend.cells

theorem fromAltAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h : UInt8) (args : Bytes) (pc len w ifs offset : Nat)
    (header : h.toNat/16=11) (tok : reader i pc len refs.length=.atom w (.ordinary h (26::args)))
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (26::args) st) := by
  have wide : w=2 := TapeBytes.stackSize _ _ _ _ _ _ _ _ 26 args header (by decide) (by decide) tok
  obtain ⟨count,wire⟩ := ordinaryPins i refs os f st old tok
  have empty : args=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at count;omega)
  subst args
  have first : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have kind : octet f ((ports s extra).bytes (pc+1))=26 := wire 1 (by simp)
  let state := MountedSeed.store s extra
  let tmp := rowTemp s 64 cs (workspace extra)
  let t := {st with code:=[]}
  let fee := fun fuel => PresentedWalk.cost s 64 cs (workspace extra) fuel 0
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ f h 26 first kind header (.inl (by decide)),stackRoute _ _ _ _ _ ops h 26 pc w (by decide) (by decide),
    wide,WalkStack.withdrawSource host os offset h st header]
  change Option.Rel _ (eval (WalkStack.plan state tmp (by decide) (ports s extra).bytes fee (h.toNat%16) 26 pc 2) f) _
  simp only [WalkStack.plan,if_true]
  let run_ := fun (b : BankRegion _ cs) n => (WalkBank.pop state b tmp n false fee).seq (WalkValue.write state tmp (by decide) (h.toNat%16))
  change Option.Rel _ (eval (WalkValue.withBank state (⟨1,by decide⟩ : Fin 64) run_) f) _
  rw [WalkStack.bankChoice state (⟨1,by decide⟩ : Fin 64) run_ f t (framedCode i refs os f st old []).1.values]
  unfold WalkStack.withdraw
  change Option.Rel _ ((t.banks[1]?).bind _) ((t.banks[1]?).bind _)
  cases has : t.banks[1]? with
  | none => exact .none
  | some v => exact pulled i refs os f t (framedCode i refs os f st old []) _ v has borrow safe

end RegScript.NanoBase.MountedTrace
