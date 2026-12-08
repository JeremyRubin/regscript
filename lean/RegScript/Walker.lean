import RegScript.Execute

namespace RegScript.Walker
open VM Wire

/-- A range retains its absolute header offset. A repeat frame retains one copy
of its body and counts down the visits. Ordinals are local to the active range. -/
inductive Task where
  | range (fuel offset : Nat) (ordinals : List Nat) (bytes : Bytes)
  | visits (fuel offset : Nat) (outer : List Nat) (body : Bytes) (ordinal left : Nat)

abbrev Decoder := UInt8 → Bytes → Option Wire.Frame
abbrev AtomStep := List Nat → Nat → UInt8 → Bytes → Machine → Option Machine

/-- Only used by the termination proof. One header can schedule a continuation
and at most 255 visits to a body at a strictly smaller parse depth. -/
private def weight : Nat → Nat
  | 0 => 1
  | n+1 => 257 * (weight n + 1)

private def pending : List Task → Nat
  | [] => 0
  | .range f _ _ _ :: ts => weight f + pending ts
  | .visits f _ _ _ _ n :: ts => (weight f + 1) * n + 1 + pending ts

private theorem weight_pos (f : Nat) : 0 < weight f := by cases f <;> simp [weight]

/-- Execute the raw ranges on the pending stack. A selected IF arm runs before
its continuation. A repeat schedules one visit at a time, restoring the outer
ordinals when the enclosing range resumes. -/
def run (decode : Decoder) (step : AtomStep) (tasks : List Task) (st : Machine) : Option Machine :=
  match tasks with
  | [] => some st
  | .range _ _ _ [] :: ts => run decode step ts st
  | .range 0 _ _ (_ :: _) :: _ => none
  | .range (f+1) off ords (header :: tail) :: ts => do
    let paid ← st.debit 1
    match ← decode header tail with
    | .success => none
    | .op args rest =>
      let next ← step ords off header args paid
      run decode step (.range f (off + 1 + args.length) ords rest :: ts) next
    | .branch sel len yes no rest =>
      let yesOff := off + len
      let noOff := yesOff + yes.length
      let resume := Task.range f (noOff + no.length) ords rest
      match ← paid.source ords.head? sel with
      | [1] => run decode step (.range f yesOff ords yes :: resume :: ts) paid
      | [] => run decode step (.range f noOff ords no :: resume :: ts) paid
      | _ => none
    | .loop count body rest =>
      guard (count.toNat ≥ 2 && body.length > 0)
      let ready ← paid.debit (units body.length)
      let start := off + 3
      run decode step (.visits f start ords body 0 count.toNat ::
        .range f (start + body.length) ords rest :: ts) ready
  | .visits _ _ _ _ _ 0 :: ts => run decode step ts st
  | .visits f off outer body i (n+1) :: ts =>
    run decode step (.range f off (i :: outer) body ::
      .visits f off outer body (i+1) n :: ts) st
termination_by pending tasks
decreasing_by
  all_goals simp only [pending, weight, Nat.mul_succ]
  all_goals first
    | omega
    | exact Nat.lt_add_of_pos_left (weight_pos _)
    | have h : count.toNat ≤ 255 := by have := count.toNat_lt; omega
      have bound := Nat.mul_le_mul_left (weight f + 1) h
      omega

end RegScript.Walker
