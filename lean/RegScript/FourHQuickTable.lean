import RegScript.FourHQuickPrefix

namespace RegScript.FourHQuickPrefix

/-- First canonical word at each width. The root has no symbols. -/
def start (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*(start count n + count n)

def hits (count : Nat → Nat) (key width : Nat) : Prop :=
  start count width ≤ reverse width key ∧ reverse width key < start count width + count width

private theorem below_next {count : Nat → Nat} {key n : Nat}
    (h : reverse n key < start count n + count n) :
    reverse (n+1) key < start count (n+1) := by
  rw [start, reverse_succ]
  omega

private theorem below_later {count : Nat → Nat} {key n m : Nat}
    (before : n < m) (h : reverse n key < start count n + count n) :
    reverse m key < start count m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (show n ≤ k by omega) with lt | rfl
    · exact below_next (Nat.lt_of_lt_of_le (ih lt) (Nat.le_add_right ..))
    · exact below_next h

theorem hit_unique {count : Nat → Nat} {key i j : Nat} (hi : hits count key i)
    (hj : hits count key j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim ((Nat.not_le_of_lt (below_later lt hi.2)) hj.1)
  · exact eq
  · exact False.elim ((Nat.not_le_of_lt (below_later gt hj.2)) hi.1)

structure Entry where
  width : Nat
  code : Nat
  symbol : Nat
deriving DecidableEq

/-- Unpack the zero-initialized quick cell only if some builder write
reached this address. Later writes would replace earlier ones. -/
def scatter (entries : List Entry) (key : Nat) (old : Option Entry := none) : Option Entry :=
  match entries with
  | [] => old
  | e :: es =>
    let hit := key % 2^e.width = accumulate e.width e.code 0
    scatter es key (if hit then some e else old)

def wellFormed (count : Nat → Nat) (entries : List Entry) : Prop :=
  ∀ e ∈ entries, e.code < 2^e.width ∧
    start count e.width ≤ e.code ∧ e.code < start count e.width + count e.width

theorem match_iff (key : Nat) (e : Entry) (word : e.code < 2^e.width) :
    key % 2^e.width = accumulate e.width e.code 0 ↔ reverse e.width key = e.code := by
  rw [← filled_iff _ _ _ word]
  constructor
  · intro h
    exact ⟨key/2^e.width, by rw [← h, Nat.mul_comm, Nat.mod_add_div]⟩
  · rintro ⟨k,rfl⟩
    rw [Nat.add_mul_mod_self_right, accumulate_eq, Nat.zero_mul, Nat.zero_add,
        Nat.mod_eq_of_lt (reverse_lt ..)]

theorem scatter_miss (es : List Entry) (key : Nat) (old : Option Entry)
    (noWrite : ∀ b ∈ es, key % 2^b.width ≠ accumulate b.width b.code 0) :
    scatter es key old = old := by
  induction es with
  | nil => rfl
  | cons b bs ih =>
    rw [scatter, if_neg (noWrite b (.head _))]
    exact ih fun z h => noWrite z (.tail _ h)

/-- Lookup selects precisely a matching entry even when entries are scattered
in symbol order, interleaving code widths. -/
theorem scatter_result (key : Nat) (es : List Entry) (old : Option Entry) (e : Entry)
    (unique : ∀ a ∈ es, ∀ b ∈ es, a.width = b.width → a.code = b.code → a = b)
    (good : wellFormed count es) (present : e ∈ es) (hit : reverse e.width key = e.code) :
    scatter es key old = some e := by
  induction es generalizing old with
  | nil => simp at present
  | cons a es ih =>
    have tailGood : wellFormed count es := fun b hb => good b (.tail _ hb)
    have tailUnique := fun b (hb : b ∈ es) c (hc : c ∈ es) =>
      unique b (.tail _ hb) c (.tail _ hc)
    rw [scatter]
    by_cases inTail : e ∈ es
    · exact ih _ tailUnique tailGood inTail
    · have head : e = a := (List.mem_cons.mp present).resolve_right inTail
      subst a
      have matchHead := (match_iff key e (good e (.head _)).1).mpr hit
      rw [if_pos matchHead]
      apply scatter_miss
      intro b hb matchB
      have gb := good b (.tail _ hb)
      have ge := good e (.head _)
      have eqB := (match_iff key b gb.1).mp matchB
      have eqWidth : b.width = e.width := hit_unique (count := count) (key := key)
        (by simpa [hits, eqB] using gb.2) (by simpa [hits, hit] using ge.2)
      have same := unique b (.tail _ hb) e (.head _) eqWidth (by rw [← eqB, ← hit, eqWidth])
      exact inTail (same ▸ hb)

end RegScript.FourHQuickPrefix
