import RegScript.CSource.Reserve.Settlement

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Receipt of both output stores, or a C rejection. The outer option
distinguishes a mismatched backing length or unsupported execution. -/
def run (tree : Tree) (args : Args) (rs : List Record) : Option (Option (Nat × Nat)) := do
  let p ← decode tree
  let e : Env := {args}
  if ← test e p.badArgs then return none
  guard (args.count = rs.length)
  let total ← number e p.total
  let seen ← test {e with acc := some ⟨total,false⟩} p.participating
  let some a ← scan p.step args ⟨total,seen⟩ rs | return none
  settle p args a

private def invalid (args : Args) :=
  args.block.isNone || !args.ticks || (!args.inputs && args.count != 0) ||
    decide ((args.block.getD 0).toNat > Compute.blockLimit)

private theorem guards (args : Args) : test {args} plan.badArgs = some (invalid args) := by
  obtain ⟨_|n,_|_,_|_,_|k⟩ := args <;> rfl

/-- A null array is permitted on an empty transaction. The input list
is ignored on every early return before the first dereference. -/
theorem early (args : Args) (rs : List Record)
    (bad : args.block = none ∨ args.ticks = false ∨ (args.inputs = false ∧ args.count ≠ 0) ∨
      (args.block.getD 0).toNat > Compute.blockLimit) :
    run source args rs = some none := by
  have no : invalid args = true := by simpa [invalid, or_assoc] using bad
  rw [run, show decode source = some plan from (Option.some_get decoded).symm]
  simp only [bind, Option.bind_some, guards, no, if_true]
  rfl

theorem run_eq (n : UInt32) (rs : List Record) (backed : Bool)
    (present : backed = false → rs = []) :
    run source ⟨some n,true,backed,rs.length⟩ rs =
      some ((rs.mapM resolve).bind (Admission.reserve n.toNat)) := by
  by_cases bound : n.toNat ≤ Compute.blockLimit
  · let args : Args := ⟨some n,true,backed,rs.length⟩
    have ok : invalid args = false := by
      cases backed <;> simp_all [invalid, args, Nat.not_lt_of_ge bound]
    have total (e : Env) : number e plan.total = some 0 := by rfl
    have seen (e : Env) : test e plan.participating = some false := by rfl
    change run source args rs = _
    rw [run, show decode source = some plan from (Option.some_get decoded).symm]
    simp only [bind, Option.bind_some, guards, ok, Bool.false_eq_true, if_false, total, seen]
    dsimp only [args]
    simp only [guard, if_true, pure, Option.bind_some, scan_eq]
    cases rs.mapM resolve with
    | none => rfl
    | some xs => exact settlement n backed rs.length xs bound
  rw [early ⟨some n,true,backed,rs.length⟩ rs (Or.inr (Or.inr (Or.inr (Nat.lt_of_not_ge bound))))]
  cases rs.mapM resolve <;> simp [Admission.reserve_eq, bound]

theorem round_trip (args : Args) (rs : List Record) :
    run (RestrictedC.Verifier.Walk.rsReserveTransaction.tree false) args rs =
      run source args rs := by rw [source_eq]

end RegScript.CSource.Reserve
