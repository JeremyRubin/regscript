import RegScript.CSource.Batch.Scratch

namespace RegScript.CSource.BatchScratch
open ReleaseControl

/-- Peak scratch in physical scan order. Each BATCH's cursor width comes
from its immutable framing. Neither its visits nor a REPEAT's trip count
affects the amount reserved. -/
def measure (d : Directory) : Nat → Depth → Bytes → Nat → Option Nat
  | _,_,[],high => some high
  | 0,_,_::_,_ => none
  | fuel+1,depth,h::tail,high => do
    match ← frame d false depth.loops h tail with
    | .special a rest => measure d fuel depth rest (max high (atom a))
    | .ordinary (.op _ rest) => measure d fuel depth rest high
    | .ordinary .success => none
    | .ordinary (.loop _ body rest) =>
      guard (depth.loops < RoutineDepth.repeatLimit)
      let next ← measure d fuel {depth with loops := depth.loops+1} body high
      measure d fuel depth rest next
    | .ordinary (.branch _ _ yes no rest) =>
      guard (depth.branches < RoutineDepth.conditionalLimit)
      let inner := {depth with branches := depth.branches+1}
      let left ← measure d fuel inner yes high
      let right ← measure d fuel inner no left
      measure d fuel depth rest right

theorem measure_eq (d : Directory) (fuel off : Nat) (depth : Depth)
    (wire : Bytes) (rev code : List Instr) (high : Nat)
    (parsed : scanRange d false fuel off depth wire rev = .code code) :
    measure d fuel depth wire (max high (peak rev)) = some (max high (peak code)) := by
  induction fuel generalizing off depth wire rev code high with
  | zero =>
    cases wire with
    | nil => cases parsed; simp [measure,reverse]
    | cons => cases parsed
  | succ fuel ih =>
    cases wire with
    | nil => cases parsed; simp [measure,reverse]
    | cons h tail =>
      simp only [scanRange] at parsed
      simp only [measure]
      cases read : frame d false depth.loops h tail with
      | none => rw [read] at parsed; cases parsed
      | some f =>
        rw [read] at parsed
        simp only [bind,Option.bind_some]
        cases f with
        | special a rest =>
          simpa [peak,instruction,Nat.max_assoc,Nat.max_left_comm,Nat.max_comm] using ih _ _ _ _ _ high parsed
        | ordinary f => cases f with
          | success => cases parsed
          | op args rest =>
            simpa [peak,instruction,atom] using ih _ _ _ _ _ high parsed
          | loop last body rest =>
            dsimp only at parsed ⊢
            split at parsed <;> try contradiction
            rename_i room
            simp only [guard, Nat.lt_of_not_ge room,if_true,pure,Option.bind_some]
            let inner := {depth with loops := depth.loops+1}
            cases sub : scanRange d false fuel (off+3) inner body [] with
            | invalid | success => rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at parsed; cases parsed
            | code xs =>
              rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at parsed
              have left := ih _ _ _ _ _ (max high (peak rev)) sub
              simp only [peak,Nat.max_zero] at left
              rw [show {depth with loops := depth.loops+1} = inner from rfl,left]
              simpa [peak,instruction,Nat.max_assoc,Nat.max_left_comm,Nat.max_comm] using ih _ _ _ _ _ high parsed
          | branch sel n yes no rest =>
            dsimp only at parsed ⊢
            split at parsed <;> try contradiction
            rename_i room
            simp only [guard,Nat.lt_of_not_ge room,if_true,pure,Option.bind_some]
            let inner := {depth with branches := depth.branches+1}
            cases l : scanRange d false fuel (off+n) inner yes [] with
            | invalid | success => rw [show {depth with branches := depth.branches+1} = inner from rfl,l] at parsed; cases parsed
            | code xs =>
              rw [show {depth with branches := depth.branches+1} = inner from rfl,l] at parsed
              have left := ih _ _ _ _ _ (max high (peak rev)) l
              simp only [peak,Nat.max_zero] at left
              rw [show {depth with branches := depth.branches+1} = inner from rfl,left]
              cases r : scanRange d false fuel (off+n+yes.length) inner no [] with
              | invalid | success => rw [r] at parsed; cases parsed
              | code ys =>
                rw [r] at parsed
                have right := ih _ _ _ _ _ (max (max high (peak rev)) (peak xs)) r
                simp only [peak,Nat.max_zero] at right
                simp only [Option.bind_some,right]
                simpa [peak,instruction,Nat.max_assoc,Nat.max_left_comm,Nat.max_comm] using ih _ _ _ _ _ high parsed

theorem main_eq (d : Directory) (code : List Instr) (parsed : scan d false d.main = .code code) :
    measure d d.main.length ⟨0,0⟩ d.main 0 = some (peak code) := by
  simpa [peak] using measure_eq d d.main.length 0 ⟨0,0⟩ d.main [] code 0 parsed

end RegScript.CSource.BatchScratch
