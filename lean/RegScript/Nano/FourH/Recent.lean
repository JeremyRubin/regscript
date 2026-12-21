import RegScript.Nano.FourH.Book
import RegScript.FourH

namespace RegScript.NanoBase.Auth.RecentRows
open FourH (Recent Distance)
open Compile BankProgram WordFrame

/-- The three recent distances occupy the three reserved word rows.
All rotations copy from oldest destination to newest. -/
def update (kind : Distance) (d : Nat) : Body (rows 0*64) :=
  let first := lower (.set (inp 0) (.literal (BitVec.ofNat 64 d)))
  let second := lower (.set (out 0) (.copy (inp 0)))
  let third := lower (.set (age 0) (.copy (out 0)))
  match kind with
  | .first => .skip
  | .second => .seq second first
  | .third | .new _ => .seq third (.seq second first)

def observe (f : Store 0) : Recent :=
  ⟨number (view f (inp 0)),number (view f (out 0)),number (view f (age 0))⟩

def initial : Store 0 := pack fun row =>
  if row = inp 0 then word 1 else if row = out 0 then word 2 else word 3

theorem initial_eq : observe initial = {} := by
  simp [observe,initial,view_pack,inp,out,age,number_word]

theorem update_eq (kind : Distance) (f : Store 0) (r : Recent) (ok : observe f = r) (d : Nat)
    (selected : d = (FourH.resolve r kind).1) (bound : d < 2^64) :
    ∃ g, run (update kind d) f = some g ∧ observe g = (FourH.resolve r kind).2 := by
  subst r
  cases kind <;> simp only [FourH.resolve,observe] at selected ⊢
  all_goals
    simp [update,run,lower_correct,copy_eq,putNat,read_write,selected,
      inp,out,age] at * <;> exact number_word _ bound

def choose (region : Layout (rows 0*64) frame) (pos : Nat) (kind : Distance) (next : Nat → Body frame) : Body frame :=
  let row := fun r => selectRows (pos+1) next ((pins r).map region.pin) 0
  match kind with
  | .new d => if d ≤ pos then next d else .reject
  | .first => row (inp 0)
  | .second => row (out 0)
  | .third => row (age 0)

theorem choose_eq (region : Layout (rows 0*64) frame) (pos : Nat) (kind : Distance) (next : Nat → Body frame)
    (f : Frame frame) (r : Recent) (held : observe (region.get f) = r) :
    run (choose region pos kind next) f = let d := (FourH.resolve r kind).1
      if d ≤ pos then run (next d) f else none := by
  have at_ (r : Fin (rows 0)) : address ((pins r).map region.pin) 0 f = number (view (region.get f) r) := by
    rw [←address_eq]; simp [address,List.foldl_map,Layout.get]
  subst r
  cases kind with
  | new d => by_cases h : d ≤ pos <;> simp [choose,FourH.resolve,h,run]
  | first | second | third => simp [choose,selectRows_eq,at_,FourH.resolve,observe,Nat.lt_succ_iff] <;> rfl

end RegScript.NanoBase.Auth.RecentRows
