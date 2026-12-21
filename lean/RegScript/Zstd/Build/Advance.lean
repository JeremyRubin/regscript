import RegScript.Zstd.Build.Program

namespace RegScript.Zstd.BuildFse
open RestrictedC.Verifier (Expr)
open Prefix (checked)

def stride (size : Nat) : Expr → Option Nat
  | .op "+" "unsigned int" (.op "+" "unsigned int"
      (.op ">>" "unsigned int" (.convert .unqual "unsigned int" (.var "size" "const unsigned int"))
        (.num a "int"))
      (.op ">>" "unsigned int" (.convert .unqual "unsigned int" (.var "size" "const unsigned int"))
        (.num b "int"))) (.convert .integral "unsigned int" (.num n "int")) => do
    guard (a < 32 ∧ b < 32)
    checked 32 ((size >>> a) + (size >>> b) + n)
  | _ => none

private def advance (size step pos : Nat) : Expr → Option Nat
  | .op "&" "unsigned int" (.op "+" "unsigned int" (.load (.var "pos" "unsigned int"))
      (.convert .unqual "unsigned int" (.var "step" "const unsigned int")))
      (.op "-" "unsigned int" (.convert .unqual "unsigned int" (.var "size" "const unsigned int"))
        (.convert .integral "unsigned int" (.num n "int"))) => do
    let sum ← checked 32 (pos+step)
    guard (n ≤ size)
    return sum &&& (size-n)
  | _ => none

/-- Execute at least one masked addition after each store. The fuel
is shared by all calls, including the one after the final store. -/
def seek (expr : Expr) (size high step pos : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel+1 => do
    let next ← advance size step pos expr
    if next ≥ high then seek expr size high step next fuel else return (next,fuel)

theorem step_limit {log : Nat} (hi : log ≤ 9) : ZstdFse.step log < 1024 := by
  have size : ZstdFse.size log ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  simp only [ZstdFse.step,Nat.shiftRight_eq_div_pow]
  omega

theorem stride_eq {log : Nat} (hi : log ≤ 9) :
    stride (2^log) code.step = some (ZstdFse.step log) := by
  change checked 32 (ZstdFse.step log) = _
  exact if_pos (Nat.lt_trans (step_limit hi) (by decide))

private theorem advance_eq {log pos : Nat} (hi : log ≤ 9) (inside : pos < 2^log) :
    advance (2^log) (ZstdFse.step log) pos code.advance = some (ZstdFse.advance log pos) ∧
      ZstdFse.advance log pos < 2^log := by
  have size : 2^log ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have step := step_limit hi
  constructor
  · change (do
      let sum ← checked 32 (pos + ZstdFse.step log)
      guard (1 ≤ 2^log)
      return sum &&& (2^log-1)) = _
    have room : pos + ZstdFse.step log < 2^32 := by omega
    simp only [checked,room,guard,show 1 ≤ 2^log from Nat.two_pow_pos _,↓reduceIte]
    rfl
  · rw [ZstdFse.advance,ZstdFse.size,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem seek_eq {log pos fuel high left : Nat} {slots : List Nat}
    (hi : log ≤ 9) (inside : pos < 2^log)
    (walk : ZstdFse.walk log high (ZstdFse.advance log pos) left fuel = some slots) :
    ∃ next rest,
      seek code.advance (2^log) high (ZstdFse.step log) pos (fuel+1) = some (next,rest) ∧
      next < high ∧ ZstdFse.walk log high next left rest = some slots := by
  induction fuel generalizing pos with
  | zero =>
    have below : ZstdFse.advance log pos < high := by
      rw [ZstdFse.walk] at walk
      split at walk
      · exact (by assumption : ZstdFse.advance log pos < high ∧ left = 0).1
      · contradiction
    refine ⟨_,_,?_,below,walk⟩
    rw [seek,(advance_eq hi inside).1]
    simp [Nat.not_le.mpr below]
  | succ fuel ih =>
    obtain ⟨move,safe⟩ := advance_eq hi inside
    rw [seek,move]
    by_cases below : ZstdFse.advance log pos < high
    · refine ⟨_,_,?_,below,walk⟩
      simp [Nat.not_le.mpr below]
    · rw [ZstdFse.walk,if_neg below] at walk
      simpa only [bind,Option.bind_some,if_pos (Nat.le_of_not_gt below)] using ih safe walk

/-- Each write names a slot in the non-tail prefix. There is no call
to seek when all frequencies are nonpositive. -/
def writes (expr : Expr) (size high step pos fuel : Nat) : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | s :: rest => do
    guard (pos < high)
    let (next,remaining) ← seek expr size high step pos fuel
    return (pos,s) :: (← writes expr size high step next remaining rest)

theorem writes_eq {log pos fuel high : Nat} {slots symbols : List Nat}
    (hi : log ≤ 9) (bound : high ≤ 2^log) (below : pos < high)
    (walk : ZstdFse.walk log high pos symbols.length fuel = some slots) :
    writes code.advance (2^log) high (ZstdFse.step log) pos fuel symbols =
      some (slots.zip symbols) := by
  induction symbols generalizing pos fuel slots with
  | nil => simp [writes]
  | cons s rest ih =>
    cases fuel with
    | zero => simp [ZstdFse.walk] at walk
    | succ fuel =>
      rw [ZstdFse.walk,if_pos below,if_neg (by simp)] at walk
      obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp walk
      obtain ⟨next,remaining,move,valid,done⟩ := seek_eq hi (Nat.lt_of_lt_of_le below bound) ok
      rw [writes,move]
      simp [guard,below,ih valid done]

end RegScript.Zstd.BuildFse
