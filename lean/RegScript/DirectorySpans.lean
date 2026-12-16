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
    obtain ⟨⟨_,s⟩,a,⟨⟨_,r⟩,b,eq⟩⟩ := h
    cases eq
    exact Nat.le_trans (ih _ b) (u32 a)

private theorem slices_le (ns : List Nat) (w : Wire) (prev : Option Bytes) (limit : Nat)
    (room : w.length ≤ limit) (prior : ∀ p ∈ prev, p.length ≤ limit) {defs : List Bytes} {main : Bytes}
    (h : splitBodies ns w prev = some (defs,main)) : ∀ body ∈ main :: defs, body.length ≤ limit := by
  induction ns generalizing w prev defs main with
  | nil => cases h; simpa [bytes] using room
  | cons n ns ih =>
    simp only [splitBodies, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,body,selected,⟨tail,last⟩,rec,eq⟩ := h
    cases eq
    have small : body.length ≤ limit := by
      unfold inheritBody at selected
      split at selected
      · exact prior body selected
      · cases selected; simp [bytes]; omega
    have rest := ih (w.drop n) (some body) (by simp; omega) (by simpa using small) rec
    simp only [List.mem_cons, forall_eq_or_imp] at rest ⊢
    exact ⟨rest.1,small,rest.2⟩

/-- Every range passed to either physical walker inherits the public
program bound, including definitions whose scan ultimately rejects. -/
theorem slice_size {program : Bytes} {d : Directory} {cost : Nat}
    (parsed : parse program = some (d,cost)) :
    ∀ body ∈ d.main :: d.routines, body.length ≤ program.length := by
  simp only [parse,layout,bind,Option.bind_eq_some_iff] at parsed
  obtain ⟨⟨hd,w1⟩,h,⟨⟨bs,used,w2⟩,a,⟨⟨n,w3⟩,b,_,_,⟨⟨ns,w4⟩,c,⟨⟨defs,main⟩,e,eq⟩⟩⟩⟩⟩ := parsed
  cases eq
  intro body mem
  apply slices_le _ _ none program.length _ (by simp) e body mem
  simpa using Nat.le_trans (lengths_le _ _ c) (Nat.le_trans (u32 b) (Nat.le_trans (banks_le _ _ _ a) (header h)))

end RegScript.ReleaseDirectory
