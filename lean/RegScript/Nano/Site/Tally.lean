import RegScript.Nano.Site.Counter
import RegScript.Nano.Operand.Route

namespace RegScript.NanoBase.WalkSite
open ControlBranch CandidateProbe TapeWalk OperandFrame

/-- A checked site walk leaves all pins outside the accumulator equal
to the original caller. An invalid prefix or a 32-bit overflow aborts. -/
def Tally (out : Layout 32 m) (f : Frame m) (p : Plan m) (delta : Option Nat) : Prop :=
  ∀ x,x<2^32 → eval p (out.put f (siteBits x)) =
    delta.bind (fun d => if x+d<2^32 then some (out.put f (siteBits (x+d))) else none)

def join (a b : Option Nat) : Option Nat := do return (←a)+(←b)

theorem Tally.zero (out : Layout 32 m) (f : Frame m) : Tally out f skip (some 0) := by
  intro x small;simp [skip,eval,run,small]

theorem Tally.invalid (out : Layout 32 m) (f : Frame m) : Tally out f reject none := fun _ _ => rfl

theorem Tally.plus (out : Layout 32 m) (f : Frame m) (v : Nat) : Tally out f (add out v) (some v) := by
  intro x small
  rw [add_eq _ _ _ x small (Layout.get_put ..)]
  simp only [Option.bind_some,Layout.put_put]

theorem Tally.seq (a : Tally out f p x) (b : Tally out f q y) : Tally out f (.seq p q) (join x y) := by
  intro n fit;rw [eval,a n fit]
  cases x with
  | none => rfl
  | some i =>
    simp only [Option.bind_some]
    by_cases room : n+i<2^32
    · rw [if_pos room,Option.bind_some,b _ room]
      cases y <;> simp [join,Nat.add_assoc]
    · rw [if_neg room]
      cases y <;> simp [join,show ∀ j,¬ n+(i+j)<2^32 by intro j;omega]

theorem Tally.jump (out : Layout 32 m) (f : Frame m) (pins : Fin w → Fin m) (limit v : Nat)
    (branches : Nat → Plan m) (delta : Option Nat) (off : ∀ i,out.localPin (pins i)=none)
    (value : number f pins=v) (room : v≤limit) (target : Tally out f (branches v) delta) :
    Tally out f (.word pins limit branches) delta := by
  intro x fit
  have keep : number (out.put f (siteBits x)) pins=number f pins := by simp [number,Layout.put,off]
  change (if number (out.put f (siteBits x)) pins≤limit then eval (branches (number (out.put f (siteBits x)) pins)) _ else none)=_
  rw [keep,value,if_pos room];exact target x fit

end RegScript.NanoBase.WalkSite
