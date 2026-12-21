import RegScript.CSource.Workspace.Cell

namespace RegScript.CSource.Workspace.Overflow

/-- Each stage runs the corresponding statements recovered from
rs_overflow_data. The host supplies a fresh cell identity and the
outcomes of realloc and malloc, which can fail independently. -/
def run (a : Allocator) (realloc : Realloc) (t : Pool) (bytes : Nat) (i : UInt32)
    (fresh : Nat) : Option Result := do
  match ← choose a t bytes i with
  | .reject => return ⟨none,t⟩
  | .reuse => access a t bytes i fresh
  | .grow n =>
    match ← resize a realloc t bytes i n with
    | .failed old => return ⟨none,old⟩
    | .ready next => access a next bytes i fresh

def lookup (a : Allocator) (realloc : Realloc) (t : Pool) (i : UInt32) (fresh : Nat) : Result :=
  if h : i.toNat < t.cells.length then
    match t.cells[i.toNat] with
    | some old => ⟨some old,t⟩
    | none => allocate a t i.toNat fresh
  else if i.toNat ≥ 1015 - t.slots then ⟨none,t⟩
  else
    let n := target t i
    if realloc t.pointer (n * 8) then allocate a (t.extended n) i.toNat fresh
    else ⟨none,t.failed⟩

theorem run_eq (a : Allocator) (realloc : Realloc) (t : Pool) (valid : t.valid)
    (bytes : Nat) (i : UInt32) (fresh : Nat) :
    run a realloc t bytes i fresh = some (lookup a realloc t i fresh) := by
  rw [run,choose_eq a t valid,lookup]
  by_cases hit : i.toNat < t.cells.length
  · rw [if_pos hit,dif_pos hit]
    simp only [bind,Option.bind_some,access_eq a t bytes i fresh hit]
    cases t.cells[i.toNat] <;> rfl
  rw [if_neg hit,dif_neg hit]
  by_cases past : i.toNat ≥ 1015 - t.slots
  · rw [if_pos past,if_pos past]
    rfl
  rw [if_neg past,if_neg past]
  obtain ⟨grow,inside,_,bound⟩ := target_bounds valid (Nat.le_of_not_gt hit) (Nat.lt_of_not_ge past)
  obtain ⟨len,_,empty⟩ := extension t (target t i) (Nat.le_of_lt grow)
  have ok : i.toNat < (t.extended (target t i)).cells.length := by rwa [len]
  have null := empty _ (Nat.le_of_not_gt hit) inside
  rw [List.getElem?_eq_getElem ok] at null
  simp only [bind,Option.bind_some,resize_eq a realloc t bytes i _ (Nat.le_of_lt grow) (by omega)]
  cases allocated : realloc t.pointer (target t i * 8) with
  | false => rfl
  | true =>
    simp only [↓reduceIte,access_eq a _ bytes i fresh ok,Option.some.inj null]

end RegScript.CSource.Workspace.Overflow
