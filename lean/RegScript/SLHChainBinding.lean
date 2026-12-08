import RegScript.SLHSpec

namespace RegScript.SLH128s
open VM (bigEndian)

/-- Actual inputs to the truncated SHA-256 calls in one WOTS+ chain. -/
def chainInputs (pre : Bytes) (first : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | n + 1, s =>
    let x := pre ++ bigEndian first 4 ++ s
    x :: chainInputs pre (first+1) n (hash16 x)

def HashCollisionBetween (left right : List Bytes) : Prop :=
  ∃ x ∈ left, ∃ y ∈ right, x ≠ y ∧ hash16 x = hash16 y

/-- Two different starting digits may put the very same signature block at
different positions on one chain. Equal endpoints then exhibit a nonempty
return to that block, or distinct hash inputs with equal truncated outputs. -/
def ChainMerge (pre : Bytes) (d e stop : Nat) (s : Bytes) : Prop :=
  (d < e ∧ chainFrom pre d (e-d) s = s) ∨
  (e < d ∧ chainFrom pre e (d-e) s = s) ∨
  HashCollisionBetween (chainInputs pre d (stop-d) s) (chainInputs pre e (stop-e) s)

private theorem chain_split (pre : Bytes) (i n k : Nat) (s : Bytes) :
    chainFrom pre i (n+k) s = chainFrom pre (i+n) k (chainFrom pre i n s) ∧
    chainInputs pre i (n+k) s = chainInputs pre i n s ++ chainInputs pre (i+n) k (chainFrom pre i n s) := by
  induction n generalizing i s with
  | zero => simp [chainFrom, chainInputs]
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨state, inputs⟩ := ih (i+1) (hash16 (pre ++ bigEndian i 4 ++ s))
    simp only [chainFrom, chainInputs, List.cons_append, state, inputs,
      show i + n.succ = i+1+n by omega, and_self]

private theorem chain_equal_or_collision (pre : Bytes) (i n : Nat) (s t : Bytes)
    (endpoints : chainFrom pre i n s = chainFrom pre i n t) :
    s = t ∨ HashCollisionBetween (chainInputs pre i n s) (chainInputs pre i n t) := by
  induction n generalizing s t i with
  | zero => exact Or.inl endpoints
  | succ n ih =>
    by_cases same : s = t
    · exact Or.inl same
    right
    let a := pre ++ bigEndian i 4 ++ s
    let b := pre ++ bigEndian i 4 ++ t
    rcases ih (i+1) (hash16 a) (hash16 b) endpoints with heq | ⟨x,hx,y,hy,hne,heq⟩
    · exact ⟨a, .head _, b, .head _, fun h => same (List.append_cancel_left h), heq⟩
    · exact ⟨x, .tail _ hx, y, .tail _ hy, hne, heq⟩

private theorem chain_ordered (pre : Bytes) (d e stop : Nat) (s : Bytes) (lt : d < e) (le : e ≤ stop)
    (ends : chainFrom pre d (stop-d) s = chainFrom pre e (stop-e) s) :
    chainFrom pre d (e-d) s = s ∨
    HashCollisionBetween (chainInputs pre d (stop-d) s) (chainInputs pre e (stop-e) s) := by
  obtain ⟨h, parts⟩ := chain_split pre d (e-d) (stop-e) s
  rw [show e-d + (stop-e) = stop-d by omega, show d + (e-d) = e by omega] at h parts
  rw [h] at ends
  rcases chain_equal_or_collision pre e (stop-e) (chainFrom pre d (e-d) s) s ends with eq | ⟨x,hx,y,hy,ne,collision⟩
  · exact Or.inl eq
  · rw [parts]
    exact Or.inr ⟨x, List.mem_append_right _ hx, y, hy, ne, collision⟩

theorem chainFrom_first_eq_or_merge (pre : Bytes) (d e stop : Nat) (s : Bytes)
    (hd : d ≤ stop) (he : e ≤ stop)
    (ends : chainFrom pre d (stop-d) s = chainFrom pre e (stop-e) s) :
    d = e ∨ ChainMerge pre d e stop s := by
  by_cases same : d = e
  · exact Or.inl same
  right
  by_cases lt : d < e
  · rcases chain_ordered pre d e stop s lt he ends with ret | collision
    · exact Or.inl ⟨lt, ret⟩
    · exact Or.inr (Or.inr collision)
  · have gt : e < d := by omega
    rcases chain_ordered pre e d stop s gt hd ends.symm with ret | ⟨x,hx,y,hy,ne,collision⟩
    · exact Or.inr (Or.inl ⟨gt, ret⟩)
    · exact Or.inr (Or.inr ⟨y, hy, x, hx, Ne.symm ne, collision.symm⟩)

end RegScript.SLH128s
