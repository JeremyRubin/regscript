import RegScript.CSource.Fault.Code

namespace RegScript.CSource.Fault

/-- Strict primitives receive evaluated operands. Only the control
nodes can leave branches unevaluated. -/
structure Steps (σ V : Type) where
  apply : Op → List V → σ → Option (V × σ)
  truth : V → Option Bool
  boolean : Bool → V

namespace Steps
variable {σ V : Type} (k : Steps σ V)

mutual
  def run : Code → σ → Option (V × σ)
    | .strict op xs, s => do
      let (args,t) ← runArgs xs s
      k.apply op args t
    | .choose _ c x y, s => do
      let (cond,t) ← run c s
      if ← k.truth cond then run x t else run y t
    | .short o _ x y, s => do
      let (lhs,t) ← run x s
      if (← k.truth lhs) = o then return (k.boolean o,t)
      let (rhs,u) ← run y t
      return (k.boolean (← k.truth rhs),u)
  def runArgs : List Code → σ → Option (List V × σ)
    | [], s => some ([],s)
    | x::xs, s => do
      let (v,t) ← run x s
      let (vs,u) ← runArgs xs t
      return (v::vs,u)
end

/- Each reached operation has its own input state and result. -/
mutual
  def Covers : Code → σ → V → σ → Prop
    | .strict op xs, s, v, t =>
      ∃ args u, CoversArgs xs s args u ∧ k.apply op args u = some (v,t)
    | .choose _ c x y, s, v, t =>
      ∃ a u b, Covers c s a u ∧ k.truth a = some b ∧
        (if b then Covers x u v t else Covers y u v t)
    | .short o _ x y, s, v, t =>
      ∃ a u b, Covers x s a u ∧ k.truth a = some b ∧
        (if b = o then v = k.boolean o ∧ t = u
         else ∃ d e, Covers y u d t ∧ k.truth d = some e ∧ v = k.boolean e)
  def CoversArgs : List Code → σ → List V → σ → Prop
    | [], s, vs, t => vs = [] ∧ t = s
    | x::xs, s, vs, t => ∃ v u rest, Covers x s v u ∧ CoversArgs xs u rest t ∧ vs = v::rest
end

theorem complete (e : Code) {s t : σ} {v : V} (ok : k.run e s = some (v,t)) :
    k.Covers e s v t := by
  induction e using Code.rec (motive_2 := fun xs => ∀ {s t vs},
      k.runArgs xs s = some (vs,t) → k.CoversArgs xs s vs t) generalizing s t v with
  | strict op xs ih =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨args,u⟩,argsOk,done⟩ := ok
    exact ⟨args,u,ih argsOk,done⟩
  | choose _ c x y hc hx hy =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨a,u⟩,test,b,truth,rest⟩ := ok
    refine ⟨a,u,b,hc test,truth,?_⟩
    cases b
    · exact hy rest
    · exact hx rest
  | short o _ x y hx hy =>
    simp only [run,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨a,u⟩,left,b,truth,rest⟩ := ok
    refine ⟨a,u,b,hx left,truth,?_⟩
    split at rest
    · rename_i yes
      rw [if_pos yes]
      cases rest; exact ⟨rfl,rfl⟩
    · rename_i no
      rw [if_neg no]
      simp only [Option.bind_eq_some_iff] at rest
      obtain ⟨⟨d,w⟩,right,e,val,done⟩ := rest
      cases done
      exact ⟨d,e,hy right,val,rfl⟩
  | nil =>
    rename_i s t vs done
    cases done; exact ⟨rfl,rfl⟩
  | cons x xs hx ih =>
    rename_i s t vs done
    simp only [runArgs,bind,Option.bind_eq_some_iff] at done
    obtain ⟨⟨v,u⟩,head,⟨rest,w⟩,tail,hit⟩ := done
    cases hit
    exact ⟨v,u,rest,hx head,ih tail,rfl⟩

end Steps
end RegScript.CSource.Fault
