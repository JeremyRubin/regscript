import RegScript.SLHSpec
import RegScript.SLHFields

namespace RegScript.SLH128s
open VM (bigEndian)

/-- A collision on these two particular byte strings for the truncated
SHA-256 primitive FIPS 205 uses at this security level. -/
def HashMerge (a b : Bytes) : Prop := a ≠ b ∧ hash16 a = hash16 b

theorem splitAppend {a b x y : Bytes} (hlen : a.length = b.length)
    (eq : a ++ x = b ++ y) : a = b ∧ x = y := by
  have first := congrArg (List.take a.length) eq
  have rest := congrArg (List.drop a.length) eq
  rw [List.take_left, hlen, List.take_left] at first
  rw [List.drop_left, hlen, List.drop_left] at rest
  exact ⟨first, rest⟩

theorem flatMap_eq_blocks (xs : List Nat) (f g : Nat → Bytes)
    (sizes : ∀ i ∈ xs, (f i).length = (g i).length)
    (eq : xs.flatMap f = xs.flatMap g) : ∀ i ∈ xs, f i = g i := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨first, rest⟩ := splitAppend (sizes i (by simp)) eq
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact first
    · exact ih (fun k hk => sizes k (by simp [hk])) rest j mem

@[simp] theorem pathFrom_length (pre : Bytes) (level index : Nat) (x : Bytes) (ss : List Bytes)
    (width : x.length = 16) : (pathFrom pre level index x ss).length = 16 := by
  induction ss generalizing level index x with
  | nil => exact width
  | cons s rest ih => exact ih _ _ _ (hash16_length _)

theorem element_width (sig : Bytes) (i : Nat) (hs : 16 * (i+1) ≤ sig.length) :
    (element sig i).length = 16 := by simp [element]; omega

theorem authPath_widths (sig : Bytes) (start height : Nat) (hs : 16 * (start+height) ≤ sig.length) :
    ∀ s ∈ authPath sig start height, s.length = 16 := by
  intro s h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have : i < height := List.mem_range.mp hi
  exact element_width sig _ (by omega)

def parentInput (pre : Bytes) (level index : Nat) (node sibling : Bytes) : Bytes :=
  pre ++ bigEndian (level + 1) 4 ++ bigEndian (index / 2) 4 ++
    (if index % 2 == 0 then node ++ sibling else sibling ++ node)

/-- Some particular level of the two authentication paths hashes distinct
inputs to the same 16 bytes. These are the actual nodes used by pathFrom. -/
def PathMerge (a b : Bytes) (level i j : Nat) (x y : Bytes) : List Bytes → Prop
  | [] => False
  | s :: ss =>
    let left := parentInput a level i x s
    let right := parentInput b level j y s
    HashMerge left right ∨
      PathMerge a b (level+1) (i/2) (j/2) (hash16 left) (hash16 right) ss

private theorem children_eq {x y s : Bytes} {i j : Nat}
    (hx : x.length = s.length) (hy : y.length = s.length)
    (eq : (if i % 2 == 0 then x ++ s else s ++ x) =
      (if j % 2 == 0 then y ++ s else s ++ y)) : x = y := by
  split at eq <;> split at eq
  · exact (splitAppend (hx.trans hy.symm) eq).1
  · obtain ⟨xs, sy⟩ := splitAppend hx eq
    exact xs.trans sy
  · obtain ⟨sy, xs⟩ := splitAppend hy.symm eq
    exact xs.trans sy
  · exact (splitAppend rfl eq).2

/-- With the same authentication siblings, equality at the root propagates
down to the two starting nodes unless a concrete parent hash collides.
Addresses and child orientation may differ between the paths. -/
theorem pathFrom_eq_or_merge (a b : Bytes) (level i j : Nat) (x y : Bytes)
    (siblings : List Bytes) (ha : a.length = b.length) (hx : x.length = 16)
    (hy : y.length = 16) (hs : ∀ s ∈ siblings, s.length = 16)
    (eq : pathFrom a level i x siblings = pathFrom b level j y siblings) :
    x = y ∨ PathMerge a b level i j x y siblings := by
  induction siblings generalizing level i j x y with
  | nil => exact .inl eq
  | cons s rest ih =>
    let l := parentInput a level i x s
    let r := parentInput b level j y s
    have parent := ih (level+1) (i/2) (j/2) (hash16 l) (hash16 r)
      (hash16_length _) (hash16_length _) (fun n hn => hs n (by simp [hn])) eq
    rcases parent with same | collision
    · by_cases input : l = r
      · have widths : (a ++ bigEndian (level+1) 4 ++ bigEndian (i/2) 4).length =
            (b ++ bigEndian (level+1) 4 ++ bigEndian (j/2) 4).length := by simp [ha]
        have kids := (splitAppend widths input).2
        have width := hs s (by simp)
        exact .inl (children_eq (hx.trans width.symm) (hy.trans width.symm) kids)
      · exact .inr (.inl ⟨input, same⟩)
    · exact .inr (.inr collision)

end RegScript.SLH128s
