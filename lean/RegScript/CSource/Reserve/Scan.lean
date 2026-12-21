import RegScript.CSource.Reserve.Resolve
import RegScript.Admission

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Compute (Input)

def add (p : Step) (args : Args) (a : Acc) (r : Record) (value : Nat) : Option Acc := do
  let e : Env := ⟨args,some a,some r,some value⟩
  if ← test e p.accumulating then
    return {a with total := (a.total + (← number e p.amount)) % 2^32}
  else return a

/-- Keep checking records even after the total exceeds the limit.
An all-default transaction can still settle at zero. -/
def scan (p : Step) (args : Args) : Acc → List Record → Option (Option Acc)
  | a, [] => some (some a)
  | a, r :: rs => do
    let some (amount,seen) ← read p args a r | return none
    let next ← add p args {a with participating := seen} r amount
    scan p args next rs

private def next (a : Acc) (i : Input) : Acc :=
  ⟨if a.total ≤ 4000000 then a.total + i.contribution else a.total,
   a.participating || i.participates⟩

private theorem add_eq (args : Args) (a : Acc) {r : Record} {i : Input}
    (ok : resolve r = some i) :
    add plan.step args {a with participating := a.participating || i.participates} r (raw i) =
      some (next a i) := by
  obtain ⟨sentinel,physical,charge⟩ := resolved ok
  let e : Env := ⟨args,some {a with participating := a.participating || i.participates},
    some r,some (raw i)⟩
  have keep : test e plan.step.accumulating = some (decide (a.total ≤ 4000000)) := by rfl
  have amount : number e plan.step.amount = some i.contribution := by
    change (if raw i == 4294967295 then some ((164 + r.physical % 2^32) % 2^32)
      else some (raw i)) = _
    rw [Nat.mod_eq_of_lt (show r.physical < 2^32 by omega),
      Nat.mod_eq_of_lt (show 164 + r.physical < 2^32 by omega), ← sentinel]
    split <;> rfl
  rw [add]
  dsimp only [e] at keep amount
  simp only [keep, amount, next, bind, Option.bind_some, decide_eq_true_eq, pure]
  split
  · rw [Nat.mod_eq_of_lt (show a.total + i.contribution < 2^32 by omega)]
  rfl

def summary (a : Acc) (xs : List Input) : Acc :=
  ⟨Admission.collect 4000000 a.total (xs.map Input.contribution),
    a.participating || xs.any Input.participates⟩

private theorem summary_cons (a : Acc) (i : Input) (xs : List Input) :
    summary a (i::xs) = summary (next a i) xs := by
  simp [summary, next, Admission.collect, Bool.or_assoc]

theorem scan_eq (args : Args) (a : Acc) (rs : List Record) :
    scan plan.step args a rs = some ((rs.mapM resolve).map (summary a)) := by
  induction rs generalizing a with
  | nil => simp [scan, summary, Admission.collect]
  | cons r rs ih =>
    rw [scan, read_eq, List.mapM_cons]
    cases ok : resolve r with
    | none => rfl
    | some i =>
      simp only [Option.map_some, bind, Option.bind_some, add_eq args a ok, ih]
      cases rs.mapM resolve <;> simp [summary_cons]

end RegScript.CSource.Reserve
