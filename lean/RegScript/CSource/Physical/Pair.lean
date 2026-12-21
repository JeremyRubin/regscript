import RegScript.CSource.Memory.OperandSize
import RegScript.CSource.Physical.Result

namespace RegScript.CSource.Physical
open VM ResidentRegisters

variable {ctx : Invocation}

private theorem retained_size {ord : Option Nat} {m t u : Machine ctx} {x : ValueInput}
    (hit : (operandInput ord).run m = some (x,t)) (live : u.live x) :
    (u.value x).length ≤ 520 := by
  rw [← ValueInput.names_length live,ValueInput.names_length ((operandInput ord).live m x t hit)]
  apply operand_size (ord := ord) (m := m) (t := t)
  simp only [operand,Source.load,hit,Option.map_some]

theorem operand_retained {ord : Option Nat} {m t u : Machine ctx} {x y : ValueInput}
    (first : (operandInput ord).run m = some (x,t))
    (second : (operandInput ord).run t = some (y,u)) :
    u.live x ∧ u.value x = t.value x := by
  obtain ⟨cells,slots⟩ := (operandInput ord).preserves t y u second
  exact Machine.retained ((operandInput ord).live m x t first) cells slots

/-- Both operands are dereferenced after the second selector and its
read charge succeed. The first span must still name the same bytes. -/
def withPair (ord : Option Nat) {k : Bytes → Bytes → ReleaseMachine.Op Unit}
    (next : ∀ a b : Bytes, a.length ≤ 520 → b.length ≤ 520 → Action ctx (k a b)) :
    Action ctx (do
      let a ← ReleaseWords.operand (ReleaseMachine.effects ord)
      let b ← ReleaseWords.operand (ReleaseMachine.effects ord)
      k a b) where
  run m := match first : (operandInput ord).run m with
    | none => none
    | some (x,t) => match second : (operandInput ord).run t with
      | none => none
      | some (y,u) =>
        (next (u.value x) (u.value y) (retained_size first (operand_retained first second).1)
          (retained_size second ((operandInput ord).live t y u second))).run u
  correct m := by
    change _ = (ReleaseWords.operand (ReleaseMachine.effects ord) (view m)).bind fun (a,s) =>
      (ReleaseWords.operand (ReleaseMachine.effects ord) s).bind fun (b,t) => k a b t
    rw [← (operandInput ord).correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i x t first
      conv => rhs; rw [first]
      change _ = (ReleaseWords.operand (ReleaseMachine.effects ord) (view t)).bind fun (b,u) =>
        k (t.value x) b u
      rw [← (operandInput ord).correct t]
      split
      · rename_i miss
        rw [miss]; rfl
      · rename_i y u second
        conv => rhs; rw [second]
        change _ = k (t.value x) (u.value y) (view u)
        conv => rhs; rw [← (operand_retained first second).2]
        apply Action.correct

end RegScript.CSource.Physical
