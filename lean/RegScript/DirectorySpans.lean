import RegScript.ReleaseDirectory

namespace RegScript.ReleaseDirectory
open Compute

private theorem uleb {fuel : Nat} {w tail : Wire} {n : Nat}
    (h : readUleb fuel w = some (n,tail)) : tail.length ≤ w.length := by
  induction fuel generalizing w n with
  | zero => cases h
  | succ fuel ih =>
    cases w with
    | nil => cases h
    | cons b bs =>
      simp only [readUleb] at h
      split at h
      · cases h; simp
      · simp only [bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨m,suf⟩,r,ok⟩ := h
        split at ok <;> try contradiction
        cases ok
        exact Nat.le_trans (ih r) (by simp)

private theorem header {w tail : Wire} {hd : Header} (h : readHeader w = some (hd,tail)) :
    tail.length ≤ w.length := by
  cases w with
  | nil => cases h
  | cons b bs =>
    simp only [readHeader] at h
    split at h <;> try contradiction
    split at h
    · split at h <;> try contradiction
      cases h; simp
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_,rest⟩,r,ok⟩ := h
      split at ok <;> try contradiction
      cases ok
      exact Nat.le_trans (uleb r) (by simp)

private theorem u32 {w tail : Wire} {n : Nat} (h : Header.readU32 w = some (n,tail)) :
    tail.length ≤ w.length := by
  unfold Header.readU32 at h
  cases rd : readUleb 5 w with
  | none => rw [rd] at h; cases h
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [rd, Option.filter_some] at h
    exact h.2.2 ▸ uleb rd

private theorem banks_le (count used : Nat) (w : Wire) {bs : List Bank} {endPos : Nat} {rest : Wire}
    (h : bankTable Header.readU32 place count used w = some (bs,endPos,rest)) : rest.length ≤ w.length := by
  induction count generalizing used w bs endPos rest with
  | zero => cases h; exact Nat.le_refl _
  | succ count ih =>
    simp only [bankTable, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,w1⟩,a,⟨⟨_,w2⟩,b,⟨_,_,⟨⟨_,_,r⟩,c,eq⟩⟩⟩⟩ := h
    cases eq
    exact Nat.le_trans (ih _ _ c) (Nat.le_trans (u32 b) (u32 a))

private theorem lengths_le (n : Nat) (w : Wire) {sizes : List Nat} {rest : Wire}
    (h : lengths Header.readU32 n w = some (sizes,rest)) : rest.length ≤ w.length := by
  induction n generalizing w sizes rest with
  | zero => cases h; exact Nat.le_refl _
  | succ n ih =>
    simp only [lengths, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,s⟩,a,_,_,⟨⟨_,r⟩,b,eq⟩⟩ := h
    cases eq
    exact Nat.le_trans (ih _ b) (u32 a)

private theorem slices_le (ns : List Nat) (w : Wire) {defs : List Bytes} {main : Bytes}
    (h : splitBodies ns w = some (defs,main)) : ∀ body ∈ main :: defs, body.length ≤ w.length := by
  induction ns generalizing w defs main with
  | nil => cases h; simp [bytes]
  | cons n ns ih =>
    simp only [splitBodies, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨⟨_,_⟩,b,eq⟩⟩ := h
    cases eq
    intro body mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact Nat.le_trans (ih _ b body (by simp)) (by simp)
    · simp [bytes,Nat.min_le_right]
    · exact Nat.le_trans (ih _ b _ (List.mem_cons_of_mem _ mem)) (by simp)

/-- Every range passed to either physical walker inherits the public
program bound, including definitions whose scan ultimately rejects. -/
theorem slice_size {program : Bytes} {d : Directory} {cost : Nat}
    (parsed : parse program = some (d,cost)) :
    ∀ body ∈ d.main :: d.routines, body.length ≤ program.length := by
  simp only [parse,layout,bind,Option.bind_eq_some_iff] at parsed
  obtain ⟨⟨hd,w1⟩,h,⟨⟨bs,used,w2⟩,a,⟨⟨n,w3⟩,b,_,_,⟨⟨ns,w4⟩,c,⟨⟨defs,main⟩,e,eq⟩⟩⟩⟩⟩ := parsed
  cases eq
  intro body mem
  have all := Nat.le_trans (slices_le _ _ e body mem)
    (Nat.le_trans (lengths_le _ _ c) (Nat.le_trans (u32 b) (Nat.le_trans (banks_le _ _ _ a) (header h))))
  simpa using all

end RegScript.ReleaseDirectory
