import RegScript.CSource.Physical.Pair

namespace RegScript.CSource.Physical
open ResidentRegisters

variable {ctx : Invocation}

private def loadSpan (m : Machine ctx) (x : ValueInput) : Option Bytes := do
  if let .pointer p n := x then
    let mem := m.cells.shared ctx.backing ctx.bankBytes m.table.arena
    guard (p.offset + n ≤ mem.capacity p.block)
  return m.value x

private theorem loadSpan_eq {m : Machine ctx} {x : ValueInput} (live : m.live x) :
    loadSpan m x = some (m.value x) := by
  cases x with
  | pointer p n =>
    have valid := (ValueInput.pointer_valid m.fits m.bound live).1
    change p.offset + n ≤
      (m.cells.shared ctx.backing ctx.bankBytes m.table.arena).capacity p.block at valid
    simp only [loadSpan,guard,if_pos valid]
    rfl
  | buffer _ | digest _ _ => rfl

/-- Retain the source pointer across the rest of the header and debit.
Only a successful preparation may dereference the operand. -/
def Source.consume {α : Type} {input : ReleaseMachine.Op Bytes}
    {checked : Bytes → ReleaseMachine.Op Unit} {prepare : Nat → ReleaseMachine.Op α}
    {finish : Bytes → α → ReleaseMachine.Op Unit}
    (src : Source ctx input) (bounded : Bounded src.load)
    (beforeLoop : ∀ n, {act : Action ctx (prepare n) // Preserves act.run})
    (complete : ∀ v a, Action ctx (finish v a))
    (checked_eq : ∀ v : Bytes, v.length ≤ 520 →
      checked v = (prepare v.length >>= finish v)) :
    Action ctx (input >>= checked) where
  run m := do
    let (x,t) ← src.run m
    let (a,u) ← (beforeLoop x.length).val.run t
    let v ← loadSpan u x
    (complete v a).run u
  correct m := by
    change _ = (input (view m)).bind
      (fun (v,s) => checked v s)
    rw [← src.correct m]
    dsimp only [bind]
    cases first : src.run m with
    | none => rfl
    | some pair =>
      obtain ⟨x,t⟩ := pair
      have live := src.live m x t first
      have small : (t.value x).length ≤ 520 := by
        apply bounded (m := m) (t := t)
        simp only [Source.load,first,Option.map_some]
      change _ = checked (t.value x) (view t)
      rw [checked_eq _ small,← ValueInput.names_length live]
      change _ = (prepare x.length (view t)).bind (fun (a,u) => finish (t.value x) a u)
      rw [← (beforeLoop x.length).val.correct t]
      dsimp only [Option.bind_some]
      cases paid : (beforeLoop x.length).val.run t with
      | none => rfl
      | some result =>
        obtain ⟨a,u⟩ := result
        obtain ⟨cells,slots⟩ := (beforeLoop x.length).property t a u paid
        obtain ⟨held,same⟩ := Machine.retained live cells slots
        simp only [Option.map_some,Option.bind_some,loadSpan_eq held,same]
        exact (complete (t.value x) a).correct u

end RegScript.CSource.Physical
