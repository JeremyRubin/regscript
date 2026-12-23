import RegScript.Nano.Mounted.ProductCharge

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement ProductALU
private abbrev cs := RawSpend.cells

theorem productPlan (i : Input s extra) (regions : BorrowedRegions i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (pos : Positioned (ports s extra) origin pc len os f)
    (area : Layout ProductALU.width (M s extra)) (tmp : Temporary s extra area)
    (host : ReleaseMachine.Host) (offset : Nat) (h k : UInt8) (args : Bytes)
    (family : h.toNat/16=11) (selected : ReleaseProduct.handles k=true)
    (size : args.length=if k=12 then 5 else 2)
    (wire : ∀ j (hj : j<(h::k::args).length),octet f ((ports s extra).bytes (pc+j))=(h::k::args)[j]) :
    let p := PresentedExecution.ports s cs extra
    Option.Rel (holds i refs os)
      (eval (ProductALU.plan p.store area (by decide) p.fee (ports s extra).bytes
        (h.toNat%16) k pc (1+ReleaseProduct.width k)) f)
      (ReleaseMachine.ordinary host os offset h (k::args) st) := by
  intro p
  let reader := (ArithmeticCall.args 64 cs (by decide)).left
  have ok : Holds reader (p.store.get f) st os.head? :=
    old.1.values.reader _ (by decide) _ _ _ _ pos.ordinal
  rw [ProductALU.plan,if_pos rfl]
  by_cases acc : k=12
  · subst k
    rw [if_pos rfl]
    match args with
    | [hi,a,b,c,d] =>
      have dest : octet f ((ports s extra).bytes (pc+2))=hi := wire 2 (by simp)
      erw [TapeInvocation.selectWord _ 255 hi.toNat _ f (congrArg UInt8.toNat dest)
        (by have := hi.toNat_lt;omega),mulAddSource reader _ st host os offset h hi a b c d ok family]
      apply productOperation i regions refs os f st old pos area tmp true _ _ (pc+3) (selectors a b c d)
      intro j used
      simp [indices] at used
      rcases used with rfl|rfl|rfl|rfl
      · exact wire 3 (by simp)
      · exact wire 4 (by simp)
      · exact wire 5 (by simp)
      · exact wire 6 (by simp)
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at size
  · simp [ReleaseProduct.handles,acc] at selected
    rw [if_neg acc]
    match args with
    | [a,b] =>
      rw [mulSource reader _ st host os offset h k a b ok family selected]
      apply productOperation i regions refs os f st old pos area tmp false _ _ (pc+2) (selectors a b 0 0)
      intro j used
      simp [indices] at used
      rcases used with rfl|rfl
      · exact wire 2 (by simp)
      · exact wire 3 (by simp)
    | [] | [_] | _::_::_::_ => simp [acc] at size

end RegScript.NanoBase.MountedTrace
