import RegScript.Nano.Control.AtomBytes
import RegScript.Nano.Presented.Execution

namespace RegScript.NanoBase.WalkFields
open CandidateProbe ControlBranch TapeWalk PresentedExecution

private theorem byte (pins : Fin 8 → Fin m) (k : UInt8) (f : Frame m) (next : Nat → Plan m)
    (read : octet f pins = k) : eval (.word pins 255 next) f = eval (next k.toNat) f := by
  exact TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat read) (by have := k.toNat_lt;omega)

theorem readFields (code : UlebSelect.BytePins m) (pc : Nat) (form : ReleaseSliceFields.Form)
    (raw : List UInt8) (next : ReleaseSliceFields.Fields → Plan m) (f : Frame m)
    (size : raw.length = ReleaseSliceFields.size form)
    (wire : ∀ j, (hj : j < raw.length) → octet f (code (pc+j)) = raw[j]) :
    eval (sliceFields code pc form next) f =
      (ReleaseSliceFields.decode form raw).bind fun spec => eval (next spec) f := by
  have sizes : raw.length = 3 ∨ raw.length = 4 := by rw [size]; cases form <;> simp [ReleaseSliceFields.size]
  match raw with
  | [a,b,c] =>
    erw [sliceFields,byte _ a _ _ (wire 0 (by simp)),byte _ b _ _ (wire 1 (by simp)),
      byte _ c _ _ (wire 2 (by simp))]
    simp only [UInt8.ofNat_toNat,←size,List.length_cons,List.length_nil,if_true]
    cases ReleaseSliceFields.decode form [a,b,c] <;> rfl
  | [a,b,c,d] =>
    erw [sliceFields,byte _ a _ _ (wire 0 (by simp)),byte _ b _ _ (wire 1 (by simp)),
      byte _ c _ _ (wire 2 (by simp))]
    rw [if_neg (by simp [←size]),byte _ d _ _ (wire 3 (by simp))]
    simp only [UInt8.ofNat_toNat,List.cons_append,List.nil_append]
    cases ReleaseSliceFields.decode form [a,b,c,d] <;> rfl
  | [] | [_] | [_,_] | _::_::_::_::_::_ => simp at sizes

def mountedFields (s : PresentedFrame.Shape) (cells extra : Nat) (h : UInt8) (pc : Nat)
    (form : ReleaseSliceFields.Form) :=
  let p := PresentedExecution.ports s cells extra
  let length := fun i => p.source.pin ((PresentedScan.authenticated s).pin (PresentedFrame.programLengthPin s i))
  let program := programSlice p (by decide) length (PresentedDirectory.capacity s)
  let tape := PresentedWalk.pins s 64 cells (workspace extra)
  sliceFields tape.bytes pc form (slice p.store (fieldArea s cells extra) (by decide) p.fee program
    ⟨h.toNat%16,Nat.mod_lt _ (by decide)⟩)

theorem shortRoute (s : PresentedFrame.Shape) (cells extra : Nat) (ops : Handlers (Machine s cells extra))
    (h : UInt8) (defs : Bool) (call : Call (Machine s cells extra))
    (pc : Nat) (refs : List (Ordinal _)) (ifs : Nat) (f : Frame (Machine s cells extra))
    (family : h.toNat/16=3) :
    let ext := workspace extra
    let tape := PresentedWalk.pins s 64 cells ext
    let arms := PresentedWalk.arms s 64 cells ext (by decide) (handlers s cells extra ops)
    octet f (tape.bytes pc)=h →
      eval (atom tape arms defs call pc 4 refs ifs) f=
      eval (mountedFields s cells extra h (pc+1) .short) f := by
  dsimp only
  intro header
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ _ _ header (by omega)]
  simp only [PresentedWalk.arms,PresentedExecution.handlers,WalkHashOps.plan,plan,family,
    if_neg (by decide : ¬3=12),if_true]
  rfl

/-- All three extended slice kinds must reach the field reader through
the mounted instruction dispatcher. In particular, 22 and 23 select
absolute and indexed PROGRAM reads. -/
theorem extendedRoute (s : PresentedFrame.Shape) (cells extra : Nat) (ops : Handlers (Machine s cells extra))
    (h k : UInt8) (form : ReleaseSliceFields.Form) (defs : Bool) (call : Call (Machine s cells extra))
    (pc : Nat) (refs : List (Ordinal _)) (ifs : Nat) (f : Frame (Machine s cells extra))
    (family : h.toNat/16=11) (selected : ReleaseSliceFields.policyForm k = some form) :
    let ext := workspace extra
    let tape := PresentedWalk.pins s 64 cells ext
    let arms := PresentedWalk.arms s 64 cells ext (by decide) (handlers s cells extra ops)
    octet f (tape.bytes pc)=h → octet f (tape.bytes (pc+1))=k →
      eval (atom tape arms defs call pc 6 refs ifs) f=
      eval (mountedFields s cells extra h (pc+2) form) f := by
  dsimp only
  intro header kind
  have codes : k=0 ∨ k=22 ∨ k=23 := by
    unfold ReleaseSliceFields.policyForm at selected
    split at selected <;> simp_all
  have routes : k.toNat<64 ∧ ¬WalkArithmetic.handles k.toNat ∧ ¬(44≤k.toNat ∧ k.toNat≤46) ∧
      WalkOrdinary.decode k.toNat=none ∧ ¬(24≤k.toNat ∧ k.toNat≤26) ∧ k.toNat≠14 := by
    rcases codes with rfl|rfl|rfl <;> decide
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ _ _ _ header kind family (.inl routes.1)]
  obtain ⟨_,arith,encoding,ordinary,stack,hash⟩ := routes
  simp only [PresentedWalk.arms,if_neg arith,if_neg encoding,ordinary,if_neg stack,
    PresentedExecution.handlers,WalkHashOps.plan,family]
  erw [byte _ _ _ _ kind]
  simp only [if_neg hash,plan,family]
  erw [byte _ _ _ _ kind]
  simp only [UInt8.ofNat_toNat,selected,if_true]
  rfl

end RegScript.NanoBase.WalkFields
