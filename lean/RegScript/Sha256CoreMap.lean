import RegScript.Sha256Core

namespace RegScript.Sha256Core

structure Preserves (s : Ops α) (t : Ops β) (f : α → β) : Prop where
  literal : ∀ n, f (s.literal n) = t.literal n
  add : ∀ a b, f (s.add a b) = t.add (f a) (f b)
  xor : ∀ a b, f (s.xor a b) = t.xor (f a) (f b)
  choose : ∀ a b c, f (s.choose a b c) = t.choose (f a) (f b) (f c)
  majority : ∀ a b c, f (s.majority a b c) = t.majority (f a) (f b) (f c)
  rotate : ∀ a n, f (s.rotate a n) = t.rotate (f a) n
  shift : ∀ a n, f (s.shift a n) = t.shift (f a) n

private def mapPair (f : α → β) (p : Array α × State α) :=
  (p.1.map f, p.2.map f)

private theorem read_map (f : α → β) (a : Array α) (i : Nat) (d : α) :
    ((a.map f)[i]?).getD (f d) = f ((a[i]?).getD d) := by
  rw [Array.getElem?_map]
  cases a[i]? <;> rfl

variable {s : Ops α} {t : Ops β} {f : α → β}
private theorem Preserves.round_eq (h : Preserves s t f) (p : Array α × State α) (i : Nat) :
    mapPair f (round s p i) = round t (mapPair f p) i := by
  obtain ⟨ws,st⟩ := p
  by_cases ext : 16 ≤ i <;>
    simp only [mapPair, round, ext, if_true, if_false, State.map, ← Array.map_push, ← h.literal,
      ← h.add, ← h.xor, ← h.choose, ← h.majority, ← h.rotate, ← h.shift, read_map]

private theorem Preserves.steps (h : Preserves s t f) (is : List Nat) (p : Array α × State α) :
    mapPair f (is.foldl (round s) p) = is.foldl (round t) (mapPair f p) := by
  induction is generalizing p with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, List.foldl_cons, ih, h.round_eq]

theorem Preserves.block_eq (h : Preserves s t f) (st : State α) (ws : Array α) :
    (block s st ws).map f = block t (st.map f) (ws.map f) := by
  have matchState := congrArg Prod.snd (h.steps (List.range 64) (ws,st))
  change ((List.foldl (round s) (ws,st) (List.range 64)).2).map f =
    (List.foldl (round t) (ws.map f,st.map f) (List.range 64)).2 at matchState
  unfold block
  rw [← matchState]
  simp only [State.map, h.add]

end RegScript.Sha256Core
