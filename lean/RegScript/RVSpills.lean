import RegScript.RVFrame
import RegScript.RVRam

namespace RegScript.RV64

/-- Host returns may clobber the link after using it to return. -/
def Restores (args result : Registers) : Prop :=
  ∀ i, i ≠ 1 → volatile i = false → result i = args i

theorem Restores.refl (s : Registers) : Restores s s := fun _ _ _ => rfl

namespace Spill

/-! The image determines a list of register and byte-offset pairs.
Spills use eight bytes each and are ordered from high to low. -/

def save (m : Alu) (s : Registers) (f : Nat) (next : Trace) :
    List (Nat × Nat) → Trace
  | [] => next
  | (i,d)::tail => .write 8 (m.plus f d) (s i) (save m s f next tail)

def restore (m : Alu) (f : Nat) (next : Registers → Trace) :
    List (Nat × Nat) → Registers → Trace
  | [], s => next s
  | (i,d)::tail, s => .read 8 (m.plus f d) fun v => restore m f next tail (put s i v)

def saves (s : Registers) (f : Nat) (fields : List (Nat × Nat)) :=
  fields.map fun (i,d) => Event.write 8 (f+d) (s i)

def loads (s : Registers) (f : Nat) (fields : List (Nat × Nat)) :=
  fields.map fun (i,d) => Event.read 8 (f+d) (s i)

theorem save_eq {span : Nat} {s : Registers} {f : Nat} {fields : List (Nat × Nat)}
    {rest : List Event} {finish : Trace → Prop} {next : Trace}
    (room : f+span < 2^64)
    (valid : ∀ x ∈ fields, x.2 < span)
    (go : next.reaches rest finish) :
    (save rv s f next fields).reaches (saves s f fields ++ rest) finish := by
  induction fields with
  | nil => exact go
  | cons x xs ih =>
    have bound := valid x (by simp)
    exact ⟨rfl, Nat.mod_eq_of_lt (by omega), rfl, ih fun y h => valid y (by simp [h])⟩

def reset (r : Registers) (fields : List (Nat × Nat)) (s : Registers) :=
  fields.foldl (fun t x => put t x.1 (r x.1)) s

theorem restore_eq {span : Nat} {s r : Registers} {f : Nat} {fields : List (Nat × Nat)}
    {finish : Trace → Prop} {next : Registers → Trace}
    (room : f+span < 2^64)
    (valid : ∀ x ∈ fields, x.2 < span ∧ r x.1 < 2^64)
    (go : (next (reset r fields s)).reaches [] finish) :
    (restore rv f next fields s).reaches (loads r f fields) finish := by
  induction fields generalizing s with
  | nil => exact go
  | cons x xs ih =>
    obtain ⟨bound, fits⟩ := valid x (by simp)
    exact ⟨rfl, Nat.mod_eq_of_lt (by omega), fits, ih (fun y h => valid y (by simp [h])) go⟩

theorem reset_eq {s r : Registers} {fields : List (Nat × Nat)} {i : Nat}
    (eq : s i = r i ∨ i ∈ fields.map Prod.fst) : reset r fields s i = r i := by
  induction fields generalizing s with
  | nil => simpa [reset] using eq
  | cons x xs ih =>
    apply ih (s := put s x.1 (r x.1))
    by_cases h : i = x.1
    · exact .inl (by simp [put, h])
    · simpa [put, h] using eq

theorem untouched_byte (r : Registers) (f : Nat) (mem : RAM) (p : Nat)
    {fields : List (Nat × Nat)}
    (away : ∀ x ∈ fields, p < f + x.2 ∨ f + x.2 + 8 ≤ p) :
    applyStores (saves r f fields) mem p = mem p := by
  induction fields generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at away
    change applyStores (saves r f xs) (storeLE mem 8 (f+x.2) (r x.1)) p = mem p
    rw [ih _ away.2]
    exact store_outside _ _ _ _ _ away.1

theorem restore_fields {span : Nat} {r : Registers} {f : Nat} {mem after : RAM}
    {fields : List (Nat × Nat)}
    (fits : ∀ i, r i < 2^64)
    (inside : ∀ x ∈ fields, x.2 + 8 ≤ span)
    (order : fields.Pairwise (fun x y => y.2 + 8 ≤ x.2))
    (agree : ∀ p, f ≤ p → p < f+span → after p = applyStores (saves r f fields) mem p) :
    consistent (loads r f fields) after := by
  induction fields generalizing mem with
  | nil => trivial
  | cons x xs ih =>
    rw [List.forall_mem_cons] at inside
    rw [List.pairwise_cons] at order
    let saved := storeLE mem 8 (f+x.2) (r x.1)
    change ∀ p, f ≤ p → p < f+span → after p = applyStores (saves r f xs) saved p at agree
    refine ⟨?_, ih inside.2 order.2 agree⟩
    have read : readLE saved 8 (f+x.2) = r x.1 := read_store _ _ _ _ (fits _)
    refine Eq.trans (read_same _ _ ?_) read
    intro p lo hi
    rw [agree p (by omega) (by omega)]
    apply untouched_byte
    intro y hy
    have earlier := order.1 y hy
    omega

end Spill
end RegScript.RV64
