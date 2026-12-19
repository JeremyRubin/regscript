import RegScript.CSource.Reserve.Plan
import RegScript.Header

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Compute (Input)

/-- Resolve a record using the wire specification. The declaration
is an option, so an explicit zero remains distinct from a default. -/
def resolve (r : Record) : Option Input :=
  if r.physical > 4000000 then none else
  match r.program with
  | none => some (.other r.physical)
  | some p =>
    if !p.backed || p.bytes.length > 4000000 || p.bytes.length > 16 * r.physical then none else
    (Compute.readHeader (p.bytes.map UInt8.toFin)).map fun (h,_) => .register r.physical h.declared

private theorem cap {bs tail : List Compute.Byte} {h : Compute.Header}
    (ok : Compute.readHeader bs = some (h,tail)) : ∀ n ∈ h.declared, n ≤ 4000000 := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    rw [Compute.readHeader] at ok
    dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · split at ok <;> cases ok
      simp
    cases u : Compute.readUleb 4 bs with
    | none => rw [u] at ok; contradiction
    | some pair =>
      obtain ⟨n,t⟩ := pair
      simp only [u, bind, Option.bind_some] at ok
      split at ok
      · contradiction
      next allowed =>
        cases ok
        simp [Bool.or_eq_true, Compute.blockLimit] at allowed
        simpa using allowed.1

def raw : Input → Nat
  | .other _ => 4294967295
  | .register _ declared => declared.getD 4294967295

/-- The C sentinel cannot collide with an explicit contribution. -/
theorem resolved {r : Record} {x : Input} (ok : resolve r = some x) :
    (if raw x == 4294967295 then 164 + r.physical else raw x) = x.contribution ∧
    r.physical ≤ 4000000 ∧ x.contribution ≤ 4000164 := by
  unfold resolve at ok
  split at ok
  · contradiction
  next size =>
    cases hp : r.program with
    | none =>
      simp only [hp, Option.some.injEq] at ok
      subst x
      simp [raw, Input.contribution]
      omega
    | some p =>
      simp only [hp] at ok
      split at ok
      · contradiction
      cases head : Compute.readHeader (p.bytes.map UInt8.toFin) with
      | none => rw [head] at ok; contradiction
      | some pair =>
        obtain ⟨h,t⟩ := pair
        have bound := cap head
        simp only [head, Option.map_some, Option.some.injEq] at ok
        subst x
        cases d : h.declared with
        | none =>
          simp [raw, Input.contribution]
          omega
        | some n =>
          have hn := bound n (by simp [d])
          have ne : n ≠ 4294967295 := by omega
          simp [raw, Input.contribution, ne]
          omega

/-- Execute the two size guards, program branch and call with the
imported initial contribution. Outer none is unsupported execution. -/
def read (p : Step) (args : Args) (a : Acc) (r : Record) : Option (Option (Nat × Bool)) := do
  let e : Env := ⟨args,some a,some r,none⟩
  if ← test e p.badSize then return none
  let initial ← number e p.sentinel
  let some s := r.program | return some (initial,a.participating)
  let e := {e with contribution := some initial}
  let seen ← test e p.mark
  if ← test {e with acc := some {a with participating := seen}} p.badProgram then return none
  let some (h,_) := Header.nativeHeader (s.bytes.map UInt8.toFin) | return none
  return some (h.declared.getD 4294967295,seen)

private theorem guard_eq (args : Args) (a : Acc) (p : Span) (n init : Nat) (bounded : n ≤ 4000000) :
    test ⟨args,some a,some ⟨n,some p⟩,some init⟩ plan.step.badProgram =
      some (!p.backed || p.bytes.length > 4000000 || p.bytes.length > 16 * n) := by
  have same : 16 * n % 2^64 = 16 * n := Nat.mod_eq_of_lt (by omega)
  change ((do
    if ← (do if !p.backed then some true else some (decide (p.bytes.length > 4000000)))
      then some true else some (decide (p.bytes.length > 16 * n % 2^64))) : Option Bool) = _
  rw [same]
  cases p.backed <;> by_cases size : p.bytes.length > 4000000 <;> simp [size]

theorem read_eq (args : Args) (a : Acc) (r : Record) :
    read plan.step args a r =
      some ((resolve r).map fun x => (raw x,a.participating || x.participates)) := by
  have size : test ⟨args,some a,some r,none⟩ plan.step.badSize =
      some (decide (r.physical > 4000000)) := by rfl
  have initial (e : Env) : number e plan.step.sentinel = some 4294967295 := by rfl
  have mark (e : Env) : test e plan.step.mark = some true := by rfl
  simp only [read, resolve, size, initial, mark, bind, Option.bind_some, decide_eq_true_eq]
  by_cases large : r.physical > 4000000
  · simp [large]
  simp only [large, if_false]
  obtain ⟨n,_|p⟩ := r
  · simp [raw, Input.participates]
  simp only [guard_eq args _ p n _ (Nat.le_of_not_gt large), Header.read_header_eq, Option.bind_some]
  split
  · rfl
  cases Compute.readHeader (p.bytes.map UInt8.toFin) with
  | none => rfl
  | some pair =>
    obtain ⟨h,t⟩ := pair
    simp [raw, Input.participates]

end RegScript.CSource.Reserve
