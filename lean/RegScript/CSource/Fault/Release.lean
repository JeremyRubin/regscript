import RegScript.CSource.Fault.Link
import RegScript.CSource.Fault.Inventory

namespace RegScript.CSource.Fault.Release
open Clang.Release (allImports)

variable {σ : Type} (rt : Runtime σ)

/-- The same body accounts for the source operations and for every
reached expression. A nested named call in the derivation is another
run at smaller depth. The two witnesses distinguish static coverage
(including untaken arms) from execution of the selected path. -/
def Checked (portable : Bool) (fuel depth : Nat) (name : String) (args : List Value)
    (s : State σ) (v : Value) (t : State σ) : Prop :=
  ∃ x ∈ allImports, key x = (name,args.length) ∧
    Clang.readDeclaration x.source = some (x.alwaysInline,x.program) ∧
    Control.supported x.program = true ∧
    (∃ tree, Inventory.body x.source = some tree ∧
      Inventory.statement x.program.body = some tree) ∧
    ∃ n frame start flow finish, depth = n+1 ∧ rt.frame x.program s = some frame ∧
      rt.bindArgs x.program.params args frame = some start ∧
      rt.Covered (rt.dispatch (resolve portable) (rt.invoke (resolve portable) fuel n))
        fuel x.program start flow finish ∧
      Runtime.result x.program flow = some v ∧ rt.leave finish = some t

theorem coverage {portable : Bool} {fuel depth : Nat} {name : String}
    {args : List Value} {s t : State σ} {v : Value}
    (ok : run rt portable fuel depth name args s = some (v,t)) :
    rt.toLibrary.call name args s = some (v,t) ∨
      Checked rt portable fuel depth name args s v t := by
  rcases named rt ok with external | ⟨x,mem,eq,called⟩
  · exact Or.inl external
  have read := Clang.Release.declarations x mem
  have shape := Control.release x mem
  have tree := Inventory.release x mem
  rw [read] at shape tree
  exact Or.inr ⟨x,mem,eq,read,Option.some.inj shape,tree,rt.covered called⟩

/-- The call premise of Steps.Covers cannot be discharged by an
unchecked direct-call stub. -/
theorem nested {portable : Bool} {fuel depth : Nat} {name ty : String}
    {args : List Value} {s t : State σ} {v : Value}
    (ok : (rt.steps (rt.dispatch (resolve portable) (rt.invoke (resolve portable) fuel depth))).apply
      (.call ty) (.fn name :: args) s = some (v,t)) :
    rt.toLibrary.call name args s = some (v,t) ∨
      Checked rt portable fuel depth name args s v t :=
  coverage rt ok

/-- Includes false returns and both implementations of floor_log2. -/
theorem entry (pooled : Bool) {portable : Bool} {fuel depth : Nat}
    {args : List Value} {s t : State σ} {v : Value}
    (ok : run rt portable fuel depth (if pooled then "rs_verify_pooled" else "rs_verify")
      args s = some (v,t)) :
    Checked rt portable fuel depth (if pooled then "rs_verify_pooled" else "rs_verify")
      args s v t := by
  refine (coverage rt ok).resolve_left ?_
  cases pooled <;> intro h <;> cases h

end RegScript.CSource.Fault.Release
