import RegScript.Nano.Mounted.ProductPlan
import RegScript.Nano.Control.AtomBytes

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk
private abbrev cs := RawSpend.cells

private theorem productTemporary (s : PresentedFrame.Shape) (extra : Nat) :
    Temporary s extra (productArea s cs extra) := by
  constructor
  · intro n l off
    exact outside_embedding _ _ _ (outside_embedding _ _ _ (outside_embedding _ _ _ off))
  · apply outside_embedding;apply outside_embedding;apply embedding_before
    apply before_symm
    intro j;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt]

private theorem routes : ∀ j : Fin 256, let k := j.val.toUInt8
    ReleaseProduct.handles k=true →
    (k.toNat<64 ∨ 166<k.toNat) ∧ ¬WalkArithmetic.handles k.toNat ∧
    ¬(44≤k.toNat ∧ k.toNat≤46) ∧ WalkOrdinary.decode k.toNat=none ∧
    ¬(24≤k.toNat ∧ k.toNat≤26) ∧ k.toNat≠14 := by decide +kernel

theorem productAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra))
    (defs : Bool) (call : Call (M s extra)) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host)
    (h k : UInt8) (args : Bytes) (pc len w ifs offset : Nat)
    (family : h.toNat/16=11) (other : ReleaseSliceFields.policyForm k=none)
    (selected : ReleaseProduct.handles k=true) (size : args.length=if k=12 then 5 else 2)
    (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h (k::args))) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h (k::args) st) := by
  obtain ⟨width,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := wire 0 (by simp)
  have kind : octet f ((ports s extra).bytes (pc+1))=k := wire 1 (by simp)
  have byte (next : Nat → Plan (M s extra)) :
      eval (.word ((ports s extra).bytes (pc+1)) 255 next) f=eval (next k.toNat) f :=
    TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat kind) (by have := k.toNat_lt;omega)
  have path := routes ⟨k.toNat,k.toNat_lt⟩ (by simpa using selected)
  simp only [UInt8.ofNat_toNat] at path
  obtain ⟨code,arith,encoding,ordinary,stack,hash⟩ := path
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ _ _ _ head kind family code]
  simp only [PresentedWalk.arms,if_neg arith,if_neg encoding,ordinary,if_neg stack,
    PresentedExecution.handlers,WalkHashOps.plan,family]
  erw [byte]
  simp only [if_neg hash,WalkFields.plan,family]
  erw [byte]
  have extent : w=1+ReleaseProduct.width k := by rw [width,List.length_cons,size,ReleaseProduct.width];omega
  simp only [UInt8.ofNat_toNat,other,selected,if_true,extent]
  exact productPlan i regions refs os f st old pos _ (productTemporary s extra) host offset h k args
    family selected size wire

end RegScript.NanoBase.MountedTrace
