import RegScript.CSource.Fault.Execute
import RegScript.CSource.Fault.ControlCoverage

namespace RegScript.CSource.Fault.Release
open RestrictedC.Verifier (Program)
open Clang (Imported)
open Clang.Release (allImports)

def selected (portable : Bool) : List Imported :=
  let common := Clang.Release.imports ++ Clang.Helpers.imports ++ Clang.Reduction.imports
  let decoder := Zstd.Recovery.imports
  if portable then
    common ++ decoder.filter (·.program.name != "floor_log2") ++ Zstd.Recovery.portable
  else common ++ decoder

/-- Both translation units have a local field helper. Their different
arities suffice to disambiguate all direct calls in these sources. -/
def key (x : Imported) := (x.program.name, x.program.params.length)

def find (portable : Bool) (name : String) (arity : Nat) :=
  (selected portable).find? (fun x => key x == (name,arity))

def resolve (portable : Bool) : Resolve :=
  fun name arity => (find portable name arity).map (·.program)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem unique (portable : Bool) : ((selected portable).map key).Nodup := by
  cases portable <;> decide +kernel

theorem imported {portable : Bool} {name : String} {arity : Nat} {x : Imported}
    (h : find portable name arity = some x) :
    x ∈ allImports ∧ key x = (name,arity) := by
  unfold find at h
  have eq := List.find?_some h
  refine ⟨?_,eq_of_beq eq⟩
  have mem := List.mem_of_find?_eq_some h
  cases portable <;> simp only [selected,Clang.Release.allImports, Bool.false_eq_true,
    if_false,if_true,List.mem_append,List.mem_filter] at mem ⊢ <;> grind

variable {σ : Type} (rt : Runtime σ)

/-- Enter through the same dispatch as a named call in an expression. -/
def run (portable : Bool) (fuel depth : Nat) (name : String) (args : List Value)
    (s : State σ) : Option (Value × State σ) :=
  rt.dispatch (resolve portable) (rt.invoke (resolve portable) fuel depth) (.fn name) args s

/-- A named call has only two possible routes. The library cases are
checked by Library.call. Every other case enters an imported body. -/
theorem named {portable : Bool} {fuel depth : Nat} {name : String} {args : List Value}
    {s t : State σ} {v : Value}
    (ok : run rt portable fuel depth name args s = some (v,t)) :
    rt.toLibrary.call name args s = some (v,t) ∨
      ∃ x ∈ allImports, key x = (name,args.length) ∧
        rt.invoke (resolve portable) fuel depth x.program args s = some (v,t) := by
  cases hit : find portable name args.length with
  | none =>
    left
    simpa [run, Runtime.dispatch, resolve, hit] using ok
  | some x =>
    obtain ⟨mem,eq⟩ := imported hit
    refine Or.inr ⟨x,mem,eq,?_⟩
    simpa [run, Runtime.dispatch, resolve, hit] using ok

end RegScript.CSource.Fault.Release
