import RegScript.Nano.Transaction.Route

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkPayload
open CandidateProbe ControlBranch TapeWalk

inductive Kind where
  | argument | read32 | compact

def Kind.code : Kind → UInt8
  | .argument => 1 | .read32 => 42 | .compact => 43

/-- The byte selected from the admitted code passes all the ordinary,
arithmetic, stack and hash dispatchers before entering the payload arm. -/
theorem route (s : PresentedFrame.Shape) (cs extra : Nat) (next : Handlers (PresentedExecution.Machine s cs extra))
    (kind : Kind) (h : UInt8) (defs : Bool) (call : Call (PresentedExecution.Machine s cs extra))
    (pc w : Nat) (refs : List (Ordinal _)) (ifs : Nat) (f : Frame (PresentedExecution.Machine s cs extra))
    (family : h.toNat/16=11) :
    let ext := PresentedExecution.workspace extra
    let p := PresentedWalk.pins s 64 cs ext
    let arms := PresentedWalk.arms s 64 cs ext (by decide) (PresentedExecution.handlers s cs extra next)
    octet f (p.bytes pc)=h → octet f (p.bytes (pc+1))=kind.code →
      eval (atom p arms defs call pc w refs ifs) f=
      eval (plan (PresentedExecution.ports s cs extra) (by decide) next.ordinary h pc w) f := by
  dsimp only
  intro header k
  have routes : ¬WalkArithmetic.handles kind.code.toNat ∧ ¬(44≤kind.code.toNat ∧ kind.code.toNat≤46) ∧
      WalkOrdinary.decode kind.code.toNat=none ∧ ¬(24≤kind.code.toNat ∧ kind.code.toNat≤26) ∧ kind.code.toNat≠14 := by
    cases kind <;> decide
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ _ _ _ header k family (.inl (by cases kind <;> decide))]
  delta PresentedWalk.arms
  simp only [if_neg routes.1,if_neg routes.2.1,routes.2.2.1,if_neg routes.2.2.2.1]
  simp only [PresentedExecution.handlers,WalkHashOps.plan,family]
  have selected (v : Fin 8 → Fin _) (body : Nat → Plan _) (value : octet f v=kind.code) :
      eval (.word v 255 body) f=eval (body kind.code.toNat) f := by
    change (if (octet f v).toNat≤255 then eval (body (octet f v).toNat) f else none)=_
    rw [value,if_pos (by have := kind.code.toNat_lt;omega)]
  change eval (.word ((PresentedWalk.pins s 64 cs (PresentedExecution.workspace extra)).bytes (pc+1)) 255 _) f=_
  rw [selected _ _ k]
  simp only [if_neg routes.2.2.2.2,WalkFields.plan,family]
  change eval (.word ((PresentedWalk.pins s 64 cs (PresentedExecution.workspace extra)).bytes (pc+1)) 255 _) f=_
  rw [selected _ _ k]
  have other : ReleaseSliceFields.policyForm kind.code = none := by cases kind <;> rfl
  have plain : ReleaseProduct.handles kind.code = false := by cases kind <;> decide
  have notSize : kind.code ≠ 11 := by cases kind <;> decide
  simp only [UInt8.ofNat_toNat,other,plain,if_neg notSize,Bool.false_eq_true,if_false,if_neg (by decide : ¬11=10)]

end RegScript.NanoBase.WalkPayload
