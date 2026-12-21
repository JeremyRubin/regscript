import RegScript.CSource.Dispatch.Table

namespace RegScript.CSource.Dispatch
open Clang

/-- A resolution identifies a real program, so two failures can never
witness agreement between the kernel reader and the release lookup. -/
def Resolves (name : String) (source : Tree) : Prop :=
  ∃ p, lookup name = some p ∧ Clang.read source = some p

theorem Resolves.iff {name : String} {source : Tree} (h : Resolves name source) (t : Tree) :
    Clang.read t = lookup name ↔ t = source := by
  obtain ⟨p,found,read⟩ := h
  rw [found]
  exact ⟨fun ok => (Clang.sound ok).trans (Clang.sound read).symm,fun eq => eq.symm ▸ read⟩

theorem Resolves.tree {name : String} {source : Tree} (h : Resolves name source) :
    (lookup name).map (fun p => p.tree false) = some source := by
  obtain ⟨p,found,read⟩ := h
  rw [found,Option.map_some,Clang.sound read]

/-- Decode the tree rebuilt from the program found by name. The proof
of success is allowed to use the individual Clang import. -/
def Resolves.select {name : String} {source : Tree} (h : Resolves name source)
    (decode : Tree → Option α) (ok : (decode source).isSome = true) : α :=
  (((lookup name).map fun p => p.tree false).bind decode).get (by
    rw [h.tree,Option.bind_some]
    exact ok)

theorem Resolves.select_ok {name : String} {source : Tree} (h : Resolves name source)
    (decode : Tree → Option α) (ok : (decode source).isSome = true) :
    some (h.select decode ok) = decode source := by
  rw [select,Option.some_get,h.tree,Option.bind_some]

end RegScript.CSource.Dispatch
