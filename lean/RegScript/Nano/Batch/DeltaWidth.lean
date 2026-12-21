import RegScript.Nano.Control.TapeField
import RegScript.Nano.Encoding.UlebWidth

namespace RegScript.NanoBase.BatchDeltaWidth
open ControlBranch CandidateProbe

private def data (pins : UlebSelect.BytePins m) (limit : Nat) (f : Frame m) :=
  List.ofFn (fun i : Fin (min limit 5) => octet f (pins i.val))

private theorem equal (pins : UlebSelect.BytePins m) (limit : Nat) (k : Nat → Plan m) (f : Frame m) :
    run (UlebWidth.compile pins (min limit 5) 32 true (fun w => lower (k w)) 5) f =
      eval (.uleb pins limit (2^32-1) (fun _ w => k w)) f := by
  let wire := data pins limit f
  have size : wire.length=min limit 5 := by simp [wire,data]
  have encoded : UlebSelect.Encoded pins f wire := by
    intro j hj i
    simp only [wire,data,List.getElem_ofFn];exact (octet_at _ _ i).symm
  rw [←size,UlebWidth.eq_source _ _ _ _ encoded]
  change _=(UlebSelect.bounded wire (2^32-1)).bind _
  unfold UlebSelect.bounded
  cases ok : ReleaseBatch.u32 wire with
  | none => rfl
  | some pair =>
    obtain ⟨v,rest⟩ := pair
    have fits : v<2^32 := by
      unfold ReleaseBatch.u32 at ok
      cases raw : ReleaseBatch.readDigits 5 wire with
      | none => simp [raw] at ok
      | some pair =>
        obtain ⟨x,rs⟩ := pair
        simp [raw,Option.filter_some] at ok
        obtain ⟨bound,rfl,_⟩ := ok
        exact bound
    simp [guard,show v≤2^32-1 by omega,correct]

private def any (pins : Fin 8 → Fin m) (is : List (Fin 8)) (yes no : Plan m) : Plan m :=
  is.foldr (fun i r => .branch (pins i) yes r) no

private theorem any_eq (pins : Fin 8 → Fin m) (is : List (Fin 8)) (yes no : Plan m) (f : Frame m) :
    eval (any pins is yes no) f=if is.any (fun i => f (pins i)) then eval yes f else eval no f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (if f (pins i) then eval yes f else eval (any pins is yes no) f)=_
    cases b : f (pins i) <;> simp [b,ih]

private def low : List (Fin 8) := (List.finRange 7).map (fun j => j.castLE (by decide))

private theorem flags (b : UInt8) :
    (b.toBitVec.getLsbD 7=decide (128≤b.toNat)) ∧
    (low.any (fun i => b.toBitVec.getLsbD i.val)=decide (0<b.toNat%128)) ∧
    ∀ bits : Fin 8,(low.drop bits.val).any (fun i => b.toBitVec.getLsbD i.val)=decide (2^bits.val≤b.toNat%128) := by
  have all : ∀ b : Fin 256,
      (b.val.toUInt8.toBitVec.getLsbD 7=decide (128≤b.val.toUInt8.toNat)) ∧
      (low.any (fun i => b.val.toUInt8.toBitVec.getLsbD i.val)=decide (0<b.val.toUInt8.toNat%128)) ∧
      ∀ bits : Fin 8,(low.drop bits.val).any (fun i => b.val.toUInt8.toBitVec.getLsbD i.val)=decide (2^bits.val≤b.val.toUInt8.toNat%128) := by
    decide +kernel
  simpa using all b.toFin

private def read (pins : UlebSelect.BytePins m) (available width : Nat) (first : Bool) (k : Nat → Plan m) : Nat → Plan m
  | 0 => .action .reject
  | fuel+1 =>
    if available=0 then .action .reject else
    let good := k 1
    let valid := if first then good else any (pins 0) low good (.action .reject)
    let short := if width≤7 then any (pins 0) (low.drop width) (.action .reject) valid else valid
    let more := if width≤7 then .action .reject else read (fun i => pins (i+1)) (available-1) (width-7) false (fun w => k (w+1)) fuel
    .branch (pins 0 7) more short

private theorem read_eq (pins : UlebSelect.BytePins m) (available width : Nat) (first : Bool) (k : Nat → Plan m) (fuel : Nat) (f : Frame m) :
    eval (read pins available width first k fuel) f=
      run (UlebWidth.compile pins available width first (fun w => lower (k w)) fuel) f := by
  induction fuel generalizing pins available width first k with
  | zero => rfl
  | succ fuel ih =>
    by_cases empty : available=0
    · simp only [read,UlebWidth.compile,empty,if_true];rfl
    · let b := octet f (pins 0)
      have obs (i : Fin 8) : f (pins 0 i)=b.toBitVec.getLsbD i.val := (octet_at ..).symm
      have msb : f (pins 0 7)=decide (128≤b.toNat) := (obs 7).trans (flags b).1
      have anyPin (xs : List (Fin 8)) := congrArg (fun g => xs.any g) (funext obs)
      have low_ := (anyPin low).trans (flags b).2.1
      have high (room : width≤7) := (anyPin (low.drop width)).trans ((flags b).2.2 ⟨width,by omega⟩)
      rw [read,UlebWidth.compile,if_neg empty,if_neg empty,select_byte _ _ b obs]
      simp only [eval,msb,decide_eq_true_eq]
      by_cases stop : b.toNat<128
      · rw [if_pos stop,if_neg (Nat.not_le.mpr stop)]
        have digit : b.toNat%128=b.toNat := Nat.mod_eq_of_lt stop
        have valid : eval (if first then k 1 else any (pins 0) low (k 1) (.action .reject)) f =
            run (if first ∨ 0<b.toNat then lower (k 1) else .reject) f := by
          cases first
          · simp only [Bool.false_eq_true,if_false,false_or,any_eq,low_,digit,decide_eq_true_eq]
            by_cases z : 0<b.toNat <;> simp [z,correct,eval,run]
          · simp [correct]
        by_cases widthOk : width≤7
        · rw [if_pos widthOk,any_eq,high widthOk,digit]
          by_cases ok : b.toNat<2^width
          · simp only [show ¬2^width≤b.toNat by omega,decide_false,Bool.false_eq_true,if_false,ok,true_and];exact valid
          · simp [ok,show 2^width≤b.toNat by omega,eval,run]
        · have ok : b.toNat<2^width := Nat.lt_of_lt_of_le stop (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤width))
          simp only [widthOk,if_false,ok,true_and];exact valid
      · rw [if_neg stop,if_pos (Nat.le_of_not_gt stop)]
        by_cases widthOk : width≤7
        · simp [widthOk,eval,run]
        · simp only [if_neg widthOk];exact ih ..

/-- Select only a field width. Each of its five bytes has one
continuation bit, with separate tests for canonical termination. -/
def plan (pins : UlebSelect.BytePins m) (limit : Nat) (k : Nat → Plan m) : Plan m :=
  read pins (min limit 5) 32 true k 5

theorem select (pins : UlebSelect.BytePins m) (limit : Nat) (k : Nat → Plan m) (f : Frame m)
    (wire rest : List UInt8) (v : Nat) (parsed : ReleaseBatch.u32 wire=some (v,rest))
    (fits : v<2^32) (width : wire.length-rest.length≤limit) (endPos : limit≤wire.length)
    (bytes : ∀ j (ok : j<limit),octet f (pins j)=wire[j]'(by omega)) :
    eval (plan pins limit k) f=eval (k (wire.length-rest.length)) f := by
  rw [plan,read_eq,equal]
  exact TapeField.select pins wire rest v (2^32-1) limit (fun _ w => k w) f parsed (by omega) width endPos bytes

end RegScript.NanoBase.BatchDeltaWidth
