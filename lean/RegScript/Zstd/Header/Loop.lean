import RegScript.Zstd.Header.Store

namespace RegScript.Zstd.Header.Fse
open RestrictedC.Verifier (Stmt Program)
open ZstdFse (tailSlot)

private def finish (input : ByteArray) (log : Nat) (s : State) : List Stmt → Reply
  | [.branch few no .absent,
      .eval (.op "=" "Input" (.unary "*" "Input" (.load (.param "in" "Input *")))
        (.load (.dot "in" "Input" (.var "h" "Header")))),
      .eval (.call "void"
        (.convert .function "void (*)(Z16Entry *, unsigned int, const int16_t *, unsigned int)"
          (.fn "build_fse" "void (Z16Entry *, unsigned int, const int16_t *, unsigned int)"))
        [.load (.param "table" "Z16Entry *"),
         .load (.unary "*" "unsigned int" (.load (.param "log" "unsigned int *"))),
         .convert .noop "const int16_t *"
           (.convert .array "int16_t *" (.var "freq" "int16_t[53]")),
         .load (.var "count" "unsigned int")]),
      .ret (.convert .truth "_Bool" (.num 1 "int"))] =>
    branch {nonzero := some s.nonzero} (failure (some log) no)
      (some (some log,some (s.freq.toList,input.extract s.h.next input.size))) few
  | _ => none

def loop (input : ByteArray) (alphabet log : Nat) (xs : List Stmt) (s : State) : Nat → Reply
  | 0 => none
  | fuel+1 =>
    match xs with
    | .whileLoop test stmt :: tail =>
      branch {remaining := some s.remaining}
        (decode input alphabet log s
          (store input alphabet log s.remaining s.freq s.nonzero
            (fun t => loop input alphabet log xs t fuel)) stmt)
        (finish input log s tail) test
    | _ => none

def run (input : ByteArray) (maxLog alphabet : Nat) : Program → Reply :=
  enter input maxLog fun log s xs => loop input alphabet log xs s (alphabet+1)

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

private theorem step (input : ByteArray) (alphabet log : Nat) (s : State) (fuel : Nat) :
    loop input alphabet log rest s (fuel+1) =
      if s.remaining = 0 then
        if s.nonzero < 2 then reject (some log)
        else some (some log,some (s.freq.toList,input.extract s.h.next input.size))
      else decode input alphabet log s
        (store input alphabet log s.remaining s.freq s.nonzero
          (fun t => loop input alphabet log rest t fuel)) body := by
  rfl

/-- Group the two optional bit reads into the count operation while
keeping the wire specification's stopping position and recursion. -/
theorem distribution_step (input : ByteArray) (alphabet pos r : Nat) (freq : Array Int) (fuel : Nat) :
    distribution bitRead input alphabet pos r freq (fuel+1) =
      if r = 0 then some (freq.toList,(pos+7)/8)
      else if freq.size ≥ alphabet then none
      else (do
        let (v,next) ← count input pos r
        let stored := freq.push (Int.ofNat v - 1)
        if v = 1 then
          let (k,stop) ← zeroRun bitRead input next alphabet
          guard (stored.size+k < alphabet)
          distribution bitRead input alphabet stop r (stored ++ Array.replicate k 0) fuel
        else distribution bitRead input alphabet next (r - (v-1+tailSlot v)) stored fuel) := by
  rw [distribution]
  by_cases done : r = 0
  · rw [if_pos done,if_pos done]
    rfl
  rw [if_neg done,if_neg done]
  by_cases full : freq.size ≥ alphabet
  · simp [guard,Nat.not_lt.mpr full,full]
  rw [if_neg full]
  simp only [guard,Nat.lt_of_not_ge full,if_true,bind,pure,Option.bind_some,count,Option.bind_assoc]
  congr 1
  funext low
  split <;> rfl

def report (input : ByteArray) (log : Nat) : Option (List Int × Nat) → Reply
  | none => reject (some log)
  | some (freq,stop) =>
    if (freq.filter (· != 0)).length < 2 then reject (some log)
    else some (some log,some (freq,input.extract stop input.size))

private def active (freq : Array Int) := (freq.toList.filter (· != 0)).length

private theorem active_push (freq : Array Int) (v : Nat) (live : v ≠ 1) :
    active (freq.push (Int.ofNat v - 1)) = active freq + 1 := by
  simp [active,show (v : Int) - 1 ≠ 0 by omega]

private theorem active_skip (freq : Array Int) (k : Nat) :
    active (freq.push 0 ++ Array.replicate k 0) = active freq := by
  simp [active]

private theorem loop_eq (input : ByteArray) (alphabet log pos r : Nat)
    (freq : Array Int) (fuel : Nat) (cap : alphabet ≤ 53)
    (valid : pos ≤ input.size*8) (small : r ≤ 512) (room : alphabet < freq.size + fuel)
    (inside : freq.size ≤ alphabet) :
    loop input alphabet log rest ⟨headerAt input pos,r,freq,active freq⟩ fuel =
      report input log (distribution bitRead input alphabet pos r freq fuel) := by
  induction fuel generalizing pos r freq with
  | zero => omega
  | succ fuel ih =>
    rw [step,distribution_step]
    dsimp only
    by_cases done : r = 0
    · rw [if_pos done,if_pos done]
      rfl
    have live : 0 < r := by omega
    rw [if_neg done,if_neg done,decode_eq input alphabet log pos r freq _ _ valid live small]
    by_cases full : freq.size ≥ alphabet
    · rw [if_pos full,if_pos full]
      rfl
    rw [if_neg full,if_neg full]
    cases read : count input pos r with
    | none => rfl
    | some pair =>
      obtain ⟨v,next⟩ := pair
      have ⟨nextOk,bound,debit⟩ := count_bound live read
      have activeOk : active freq ≤ freq.size := by
        simpa [active] using List.length_filter_le (fun f : Int => f != 0) freq.toList
      simp only [bind,Option.bind_some]
      rw [store_eq input alphabet log r freq _ _ next v cap (by omega)
          nextOk small bound debit activeOk]
      dsimp only
      by_cases zero : v = 1
      · rw [if_pos zero,if_pos zero]
        cases skip : zeroRun bitRead input next alphabet with
        | none => rfl
        | some pair =>
          obtain ⟨k,stop⟩ := pair
          have stopOk := stop_valid skip
          have f : Int.ofNat v - 1 = 0 := by rw [zero]; rfl
          rw [f]
          simp only [Option.bind_some,guard,Array.size_push]
          by_cases fits : freq.size+1+k < alphabet
          · rw [if_pos fits,if_pos fits]
            rw [← active_skip freq k]
            exact ih stop r _ stopOk small (by simp; omega) (by simp; omega)
          · rw [if_neg fits,if_neg fits]
            rfl
      · rw [if_neg zero,if_neg zero,← active_push freq v zero]
        exact ih next _ _ nextOk (by omega) (by simp; omega) (by simp; omega)

/-- The complete reader returns the initialized log and the normalized
frequency request only after updating the caller's input cursor. -/
theorem run_eq (input : ByteArray) (maxLog alphabet : Nat)
    (limit : maxLog ≤ 9) (cap : alphabet ≤ 53) :
    run input maxLog alphabet imported.program =
      if 4 ≤ input.size*8 then
        let log := bitRead input 0 4 + 5
        if log > maxLog then reject none else
          report input log (distribution bitRead input alphabet 4 (2^log) #[] (alphabet+1))
      else reject none := by
  rw [run,enter_eq]
  split
  · rename_i valid
    dsimp only
    split
    · rfl
    · rename_i accepted
      have small : 2^(bitRead input 0 4 + 5) ≤ 512 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show bitRead input 0 4 + 5 ≤ 9 by omega)
      exact loop_eq input alphabet _ _ _ #[] _ cap valid small (by simp) (by simp)
  · rfl

end RegScript.Zstd.Header.Fse
