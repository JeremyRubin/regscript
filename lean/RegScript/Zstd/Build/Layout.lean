import RegScript.ZstdEntropy

/-! Shared FSE table layout and row semantics. -/
namespace RegScript.Zstd.BuildFse

def rare (freq : List Int) (s := 0) :=
  ((freq.zipIdx s).filterMap fun (f,i) => if f = -1 then some i else none).reverse

def positive (freq : List Int) (s := 0) :=
  (freq.zipIdx s).flatMap fun (f,i) => List.replicate f.toNat i

def Fits (freq : List Int) (size : Nat) := ∀ f ∈ freq, -1 ≤ f ∧ f ≤ (size : Int)

/-- Normalized distributions used by read_fse and the predefined
sequence tables, including the capacity of the local next array. -/
structure Valid (log : Nat) (freq : List Int) : Prop where
  lo : 5 ≤ log
  hi : log ≤ 9
  cap : freq.length ≤ 53
  range : Fits freq (2^log)
  active : 2 ≤ (freq.filter (· != 0)).length
  total : (positive freq).length + (rare freq).length = 2^log

abbrev Rows := Array Nat × Array Entry

def reference (log s : Nat) (acc : Rows) : Option (ForInStep Rows) := do
  let state ← acc.1[s]?
  let bits := log - state.log2
  return .yield (acc.1.setIfInBounds s (state+1),
    acc.2.push ⟨state * 2^bits - 2^log,s,bits⟩)

def Live (log : Nat) (next : Array Nat) (symbols : List Nat) :=
  ∀ s ∈ symbols, ∃ n, next[s]? = some n ∧ 0 < n ∧ n + symbols.length ≤ 2 * 2^log

theorem scaled {log state : Nat} (pos : 0 < state) (lt : state < 2 * 2^log) :
    state.log2 ≤ log ∧ 2^log ≤ state <<< (log-state.log2) ∧
      state <<< (log-state.log2) < 2 * 2^log := by
  have lower := Nat.log2_self_le (Nat.ne_of_gt pos)
  have upper := Nat.lt_log2_self (n := state)
  have width : state.log2 ≤ log := by
    apply Nat.le_of_not_gt
    intro bad
    have rev := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show log+1 ≤ state.log2 by omega)
    rw [Nat.pow_succ] at rev
    omega
  have low := Nat.mul_le_mul_right (2^(log-state.log2)) lower
  have high := Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos (log-state.log2))
  rw [← Nat.pow_add,Nat.add_sub_of_le width] at low
  rw [← Nat.pow_add,show state.log2+1+(log-state.log2) = log+1 by omega,Nat.pow_succ] at high
  rw [Nat.shiftLeft_eq]
  exact ⟨width,low,by omega⟩

end RegScript.Zstd.BuildFse
