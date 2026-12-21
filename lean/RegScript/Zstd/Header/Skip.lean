import RegScript.Zstd.Header.Count

namespace RegScript.Zstd.Header.Fse
open RestrictedC.Verifier (Stmt)
open Prefix (checked)

def skipping : Stmt :=
  match effects with
  | [_,.branch _ _ skip] => skip
  | _ => .absent

abbrev Resume := Header → Nat → Reply

/-- Each pass advances count over an initialized zero prefix. The
full test runs before the loop can repeat, even for a final zero. -/
def skip (input : ByteArray) (alphabet log : Nat) (next : Resume) (stmt : Stmt)
    (h : Header) (n : Nat) : Nat → Reply
  | 0 => none
  | fuel+1 =>
    match stmt with
    | .block [.declare [⟨"skip","unsigned int",none,none,false⟩],
        .doLoop (.block [.branch failed bad .absent,
          .eval (.update "+=" "unsigned int" "unsigned int" (.var "count" "unsigned int") delta),
          .branch full no .absent]) more] => do
      read input h (← fieldWidth {} "skip" failed) (failure (some log) bad) fun t k => do
        let added ← checked 32 (n + (← word {skip := some k} delta))
        let s : Scope := {alphabet := some alphabet,count := some added,skip := some k}
        branch s (failure (some log) no)
          (branch s (skip input alphabet log next stmt t added fuel) (next t added) more) full
    | _ => none

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

private theorem step (input : ByteArray) (alphabet log : Nat) (next : Resume)
    (h : Header) (n fuel : Nat) :
    skip input alphabet log next skipping h n (fuel+1) =
      read input h 2 (reject (some log)) fun t k =>
        (checked 32 (n+k)).bind fun added =>
          if added ≥ alphabet then reject (some log)
          else if k = 3 then skip input alphabet log next skipping t added fuel
          else next t added := by
  rfl

theorem stop_valid {input pos fuel k stop}
    (ok : zeroRun bitRead input pos fuel = some (k,stop)) : stop ≤ input.size*8 := by
  induction fuel generalizing pos k with
  | zero => contradiction
  | succ fuel ih =>
    rw [zeroRun] at ok
    simp only [bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨n,read,ok⟩ := ok
    split at ok
    · cases ok
      simp [forward,guard,Option.bind_eq_some_iff] at read
      exact read.1
    · simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨⟨j,p⟩,tail,ok⟩ := ok
      cases ok
      exact ih tail

/-- The immediate guard after each skip gives the same decision as
checking the whole run. A continuing run strictly advances count, so
a fuel of alphabet is sufficient after the first frequency store. -/
theorem skip_eq (input : ByteArray) (alphabet log : Nat) (next : Resume)
    (pos n fuel : Nat) (cap : alphabet ≤ 53) (valid : pos ≤ input.size*8)
    (inside : n ≤ alphabet) (positive : 0 < fuel) (room : alphabet ≤ n + fuel) :
    skip input alphabet log next skipping (headerAt input pos) n fuel =
      match zeroRun bitRead input pos fuel with
      | none => reject (some log)
      | some (k,stop) =>
        if n + k < alphabet then next (headerAt input stop) (n+k) else reject (some log) := by
  induction fuel generalizing pos n with
  | zero => omega
  | succ fuel ih =>
    rw [step,read_eq input pos 2 _ _ valid (by decide),zeroRun]
    by_cases enough : pos+2 ≤ input.size*8
    · rw [if_pos enough]
      let k := bitRead input pos 2
      have small : k < 4 := bitRead_bound ..
      have read : forward bitRead input pos 2 = some k := by simp [forward,guard,enough,k]
      have fits : n+k < 2^32 := by omega
      rw [read,checked,if_pos fits]
      simp only [bind,pure,Option.bind_some]
      by_cases last : k < 3
      · rw [if_pos last,if_neg (show k ≠ 3 by omega)]
        by_cases ok : n+k < alphabet
        · rw [if_neg (by omega : ¬ n+k ≥ alphabet)]
          simp [ok]
          rfl
        · rw [if_pos (by omega : n+k ≥ alphabet)]
          simp [ok]
      · have three : k = 3 := by omega
        rw [if_neg last,if_pos three]
        by_cases full : n+k ≥ alphabet
        · rw [if_pos full]
          cases zeroRun bitRead input (pos+2) fuel with
          | none => rfl
          | some pair =>
            obtain ⟨j,p⟩ := pair
            simp [show ¬ n + (k+j) < alphabet by omega]
        · rw [if_neg full,ih (pos+2) (n+k) enough (by omega) (by omega) (by omega)]
          cases zeroRun bitRead input (pos+2) fuel with
          | none => rfl
          | some pair =>
            obtain ⟨j,p⟩ := pair
            simp [Nat.add_assoc]
    · have read : forward bitRead input pos 2 = none := by
        simp [forward,guard,enough]
      rw [read,if_neg enough]
      rfl

end RegScript.Zstd.Header.Fse
