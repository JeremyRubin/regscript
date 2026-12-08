import RegScript.SLHSpec
import RegScript.Base

namespace RegScript.VM

@[simp] theorem hashN_sha256_16 (ctx : Context) (pre : Bytes) :
    hashN {ctx with sha256 := Hash.sha256} 16 pre = some (SLH128s.hash16 pre) := by
  simp [hashN, SLH128s.hash16, guard]

/-- The register VM's CHAIN kernel agrees with the WOTS+ chain, for every
address prefix, starting digit, number of rounds, and starting node. -/
theorem chainRounds_slh (ctx : Context) (pre : Bytes) (first rounds : Nat) (node : Bytes) :
    chainRounds {ctx with sha256 := Hash.sha256} pre 4 16 first rounds node =
      some (SLH128s.chainFrom pre first rounds node) := by
  induction rounds generalizing first node with
  | zero => rfl
  | succ k ih => simp [chainRounds, SLH128s.chainFrom, ih]

/-- FORS and XMSS consume 16 bytes for each authentication node and leave
the rest of the stream intact. This holds for arbitrary sibling values. -/
theorem pathLevels_slh (ctx : Context) (pre : Bytes) (level index : Nat) (node : Bytes)
    (siblings : List Bytes) (tail : Bytes) (st : Machine)
    (widths : ∀ s ∈ siblings, s.length = 16) :
    pathLevels {ctx with sha256 := Hash.sha256} pre 4 16 level index siblings.length node
      {st with stream := siblings.flatten ++ tail} =
      some (SLH128s.pathFrom pre level index node siblings, {st with stream := tail}) := by
  induction siblings generalizing level index node with
  | nil => simp [pathLevels, SLH128s.pathFrom]
  | cons s rest ih =>
    have hs := widths s (by simp)
    have ht : ∀ x ∈ rest, x.length = 16 := fun x hx => widths x (by simp [hx])
    simp only [List.length_cons, List.flatten_cons, List.append_assoc, pathLevels,
      Machine.read, List.length_append, hs, Nat.le_add_right, Nat.reduceLeDiff,
      true_and, ↓reduceIte, bind, Option.bind]
    rw [← hs, List.take_left, List.drop_left, hs]
    simp [SLH128s.pathFrom, ih _ _ _ ht]

theorem Machine.read_stream_length {st next : Machine} {n : Nat} {value : Bytes}
    (h : st.read n = some (value,next)) : st.stream.length = next.stream.length + n := by
  unfold Machine.read at h
  split at h
  · rename_i guard
    cases h
    simp
    omega
  · contradiction

theorem Machine.debit_stream {st next : Machine} {cost : Nat}
    (h : st.debit cost = some next) : next.stream = st.stream := by
  unfold Machine.debit at h
  split at h <;> cases h
  rfl

theorem Machine.write_stream {st next : Machine} {dest : Nat} {value : Bytes}
    (h : st.write dest value = some next) : next.stream = st.stream := by
  simp only [Machine.write, guard, pure, bind, failure, Alternative.failure, Option.bind] at h
  split at h <;> try contradiction
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

theorem pathLevels_stream_length {ctx : Context} {pre node root : Bytes}
    {width n level index depth : Nat} {st final : Machine}
    (h : pathLevels ctx pre width n level index depth node st = some (root, final)) :
    st.stream.length = final.stream.length + depth * n := by
  induction depth generalizing level index node st with
  | zero => simp [pathLevels] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ k ih =>
    simp only [pathLevels, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨sibling, next⟩, read, parent, _, run⟩ := h
    have h₁ := Machine.read_stream_length read
    have h₂ := ih run
    rw [h₁, h₂, Nat.succ_mul, Nat.add_assoc]

end RegScript.VM
