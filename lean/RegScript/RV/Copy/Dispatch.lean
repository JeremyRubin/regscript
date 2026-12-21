import RegScript.RV.Copy.Frame

namespace RegScript.RVCopyLiterals
open RV64

set_option maxRecDepth 8192

theorem plus_fits {x y : Nat} (bound : x+y < 2^64) : rv.plus x y = x+y :=
  Nat.mod_eq_of_lt bound

theorem move {x : Nat} (fits : x < 2^64) : rv.plus x 0 = x :=
  plus_fits fits

def args (m : Alu) (s : Registers) (kind : Nat) :=
  put (put (put s 8 (m.plus (s 13) 0)) 9 (m.plus (s 11) 0)) 13 (m.signed 32 kind)

theorem choose (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+4) 8 s =
      .read 4 (m.plus (s 11) 8) fun kind =>
        if m.signed 32 kind = 0 then execute m code k 24 (args m s kind)
        else execute m code k 12 (args m s kind) := by rfl

def nonraw (m : Alu) (s : Registers) :=
  put (put s 11 (m.plus (s 10) 0)) 10 (m.plus 0 1)

theorem select_kind (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 12 s =
      if s 13 ≠ m.plus 0 1 then execute m code k 30 (nonraw m s)
      else execute m code k 15 (nonraw m s) := by rfl

theorem coded (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+1) 30 s =
      if s 8 = 0 then execute m code k 154 s else execute m code k 31 s := by rfl

theorem Frame.args {r s : Registers} {f : Nat} (frame : Frame r f s) (kind : Nat) :
    Frame r f (RVCopyLiterals.args rv s kind) :=
  ((frame.write (by decide)).write (by decide)).write (by decide)

theorem Frame.nonraw {r s : Registers} {f : Nat} (frame : Frame r f s) :
    Frame r f (RVCopyLiterals.nonraw rv s) :=
  (frame.write (by decide)).write (by decide)

/-- A zero-length coded copy returns before fetching a stream or table. -/
theorem call_empty {r : Registers} {f kind : Nat} (stack : Stack r f)
    (space : r 11+12 ≤ 2^64) (compressed : kind = 2 ∨ kind = 3) (empty : r 13 = 0) :
    (linked copyLiteralsBytes 25 r).reaches
      (saves r f ++ .read 4 (r 11+8) kind :: loads r f) (Returned r 1) := by
  refine enter_trace (k := 17) stack ?_
  rw [choose rv _ 13]
  refine ⟨rfl, plus_fits (by change r 11+8 < 2^64; omega), by omega, ?_⟩
  dsimp only
  rw [if_neg (by rcases compressed with rfl | rfl <;> decide), select_kind rv _ 10]
  rw [if_pos (by
    change rv.signed 32 kind ≠ rv.plus 0 1
    rcases compressed with rfl | rfl <;> decide), coded rv _ 9]
  rw [if_pos (by change rv.plus (r 13) 0 = 0; rw [empty]; rfl)]
  exact leave (k := 0) stack ((Frame.enter r f).args kind).nonraw rfl

end RegScript.RVCopyLiterals
