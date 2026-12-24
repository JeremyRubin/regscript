import RegScript.Nano.Control.AtomPrefix
import RegScript.Nano.Control.RangePath

namespace RegScript.NanoBase.AtomPath
open ProgramTokens ReleaseControl

private def All (P : Atom → Prop) (xs : List Instr) := ∀ pc a os, At pc a os xs → P a

private theorem atoms (rd : Reader) (mode : Bool) (P : Atom → Prop)
    (satisfies : ∀ pc len depth w a,rd pc len depth=.atom w a → P a)
    (fuel pc len : Nat) (d : Depth) (xs : List Instr)
    (parsed : range rd mode fuel pc len d []=.code xs) : All P xs := by
  induction fuel generalizing pc len d xs with
  | zero =>
    cases len with
    | zero => cases parsed;intro _ _ _ h;cases h
    | succ k => cases parsed
  | succ fuel ih =>
    cases len with
    | zero => cases parsed;intro _ _ _ h;cases h
    | succ k =>
      cases tok : rd pc (k+1) d.loops with
      | invalid => simp [range,tok] at parsed
      | marker => cases mode <;> simp [range,tok] at parsed
      | atom w op =>
        obtain ⟨tail,rest,rfl⟩ := atom parsed tok
        intro target a os found
        cases found with
        | here => exact satisfies _ _ _ _ _ tok
        | tail _ next => exact ih _ _ _ _ rest _ _ _ next
      | loop last w =>
        obtain ⟨body,tail,inside,rest,rfl⟩ := loop parsed tok
        intro target a os found
        cases found with
        | loop _ _ _ _ next => exact ih _ _ _ _ inside _ _ _ next
        | tail _ next => exact ih _ _ _ _ rest _ _ _ next
      | branch c h y z =>
        obtain ⟨yes,no,tail,yesOk,noOk,rest,rfl⟩ := branch parsed tok
        intro target a os found
        cases found with
        | left _ _ _ next => exact ih _ _ _ _ yesOk _ _ _ next
        | right _ _ _ next => exact ih _ _ _ _ noOk _ _ _ next
        | tail _ next => exact ih _ _ _ _ rest _ _ _ next

/-- Every atom below any admitted sequence, loop or branch was read at
an actual position in this same complete backing program. -/
theorem scanAtoms (d : Directory) (mode : Option Nat) (wire : Bytes) (code : List Instr)
    (scanned : ReleaseControl.scan d mode wire=.code code) (P : Atom → Prop)
    (step : ∀ pc len depth w a,source d mode wire pc len depth=.atom w a → P a)
    (pc : Nat) (op : Atom) (os : List Nat) (found : At pc op os code) : P op := by
  have eq := ProgramTokens.scan_eq d mode wire
  rw [Scanner.frame_eq] at eq
  exact atoms _ mode.isSome P step wire.length 0 wire.length ⟨0,0⟩ code (eq.trans scanned) pc op os found

theorem routineAtoms (d : Directory) (base : Nat) (wire : Bytes) (r : Routine) (defined : routine d (base,wire)=some r)
    (P : Atom → Prop) (step : ∀ pc len depth w a,source d (some base) wire pc len depth=.atom w a → P a)
    (pc : Nat) (op : Atom) (os : List Nat) (found : At pc op os r.code) : P op := by
  unfold routine routineUsing at defined
  cases read : ReleaseControl.scan d (some base) wire with
  | invalid | success => simp [read] at defined
  | code xs =>
    simp [read] at defined
    subst r
    exact scanAtoms d (some base) wire xs read P step _ _ _ found

end RegScript.NanoBase.AtomPath
