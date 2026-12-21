import RegScript.CSource.Memory.OperandSize
import RegScript.CSource.Physical.Result

namespace RegScript.CSource.Physical
open VM ResidentRegisters

variable {ctx : Invocation} {left right : ReleaseMachine.Op Bytes}

def Bounded (reader : Action ctx left) : Prop :=
  ∀ {m t : Machine ctx} {v : Bytes}, reader.run m = some (v,t) → v.length ≤ 520

theorem operand_retained {a : Source ctx left} {b : Action ctx right}
    (keep : Preserves b.run) {m t u : Machine ctx} {x : ValueInput} {y : Bytes}
    (first : a.run m = some (x,t)) (second : b.run t = some (y,u)) :
    u.live x ∧ u.value x = t.value x := by
  obtain ⟨cells,slots⟩ := keep t y u second
  exact Machine.retained (a.live m x t first) cells slots

/-- The second read can consume a selector, inline bytes, or a bank
read charge. Dereference the first input only after all of that succeeds. -/
def withInputs (a : Source ctx left) (b : Action ctx right)
    (keep : Preserves b.run) (ha : Bounded a.load) (hb : Bounded b)
    {k : Bytes → Bytes → ReleaseMachine.Op Unit}
    (next : ∀ x y : Bytes, x.length ≤ 520 → y.length ≤ 520 → Action ctx (k x y)) :
    Action ctx (do
      let x ← left
      let y ← right
      k x y) where
  run m := match first : a.run m with
    | none => none
    | some (x,t) => match second : b.run t with
      | none => none
      | some (y,u) =>
        have eq := (operand_retained (a := a) (b := b) keep first second).2
        have hx : (t.value x).length ≤ 520 := ha (m := m) (t := t)
          (by simp only [Source.load,first,Option.map_some])
        (next (u.value x) y (by rw [eq]; exact hx) (hb second)).run u
  correct m := by
    change _ = (left (view m)).bind fun (x,s) => (right s).bind fun (y,t) => k x y t
    rw [← a.correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i x t first
      conv => rhs; rw [first]
      change _ = (right (view t)).bind fun (y,u) => k (t.value x) y u
      rw [← b.correct t]
      split
      · rename_i miss
        rw [miss]; rfl
      · rename_i y u second
        conv => rhs; rw [second]
        change _ = k (t.value x) y (view u)
        conv => rhs; rw [← (operand_retained (a := a) (b := b) keep first second).2]
        apply Action.correct

def withPair (ord : Option Nat) {k : Bytes → Bytes → ReleaseMachine.Op Unit}
    (next : ∀ a b : Bytes, a.length ≤ 520 → b.length ≤ 520 → Action ctx (k a b)) :
    Action ctx (do
      let a ← ReleaseWords.operand (ReleaseMachine.effects ord)
      let b ← ReleaseWords.operand (ReleaseMachine.effects ord)
      k a b) :=
  withInputs (operandInput ord) (operand ord) (operandInput ord).preserves_load
    (fun h => operand_size h) (fun h => operand_size h) next

end RegScript.CSource.Physical
