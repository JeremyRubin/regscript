import RegScript.CSource.Memory.Input
import RegScript.CSource.Memory.Payload
import RegScript.ReleaseBatch

namespace RegScript.CSource.Reader

/-- Observe a checked field at the boundary where the walk represents
a subspan by its contents. All the field proofs allow nonzero offsets. -/
def field (read : Bytes → Reader → Option (α × Reader)) (xs : Bytes) : Option (α × Bytes) := do
  let (a,next) ← read xs (start xs)
  return (a,next.unread xs)

theorem byte_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    {f : UInt8 × Reader → Option α} {g : UInt8 × Bytes → Option α}
    (step : ∀ b next, Live next memory sizeMax → f (b,next) = g (b,next.unread memory)) :
    (byte? memory r >>= f) =
      ((match r.unread memory with | [] => none | b::tail => some (b,tail)) >>= g) := by
  have h := byte_spec live
  generalize byte? memory r = x at h ⊢
  cases xs : r.unread memory with
  | nil => rw [xs] at h; cases h; rfl
  | cons b bs =>
    rw [xs] at h
    cases h with
    | @some p _ same =>
      obtain ⟨v,t⟩ := p
      obtain ⟨rfl,valid,rfl⟩ := same
      exact step v t valid

theorem payload_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (n : Nat) {f : Bytes × Reader → Option α} {g : Bytes × Bytes → Option α}
    (step : ∀ bs next, Live next memory sizeMax → f (bs,next) = g (bs,next.unread memory)) :
    (payload r memory n >>= f) = ((if n ≤ (r.unread memory).length then
      some ((r.unread memory).take n,(r.unread memory).drop n) else none) >>= g) := by
  rw [payload_step live]
  split
  · rename_i room
    rw [unread_length live] at room
    rw [← unread_skip]
    exact step _ _ (skip_live live room)
  · rfl

theorem u32_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    {f : Nat × Reader → Option α} {g : Nat × Bytes → Option α}
    (step : ∀ n next, Live next memory sizeMax → f (n,next) = g (n,next.unread memory)) :
    (word? memory r >>= f) = (ReleaseBatch.u32 (r.unread memory) >>= g) := by
  let lift := fun p : Nat × List Compute.Byte => g (p.1,p.2.map UInt8.ofFin)
  refine (word_bind live (g := lift) ?_).trans ?_
  · intro n t valid _
    simp [lift,wire,List.map_map,Function.comp_def,step n t valid]
  · rw [wire,← Header.read_u32_eq,← ReleaseBatch.u32_native]
    cases ReleaseBatch.u32 (r.unread memory) with
    | none => rfl
    | some p =>
      obtain ⟨n,bs⟩ := p
      change g (n,(bs.map UInt8.toFin).map UInt8.ofFin) = g (n,bs)
      simp [List.map_map,Function.comp_def]

theorem field_word (xs : Bytes) : field word? xs = ReleaseBatch.u32 xs := by
  have h := u32_bind (start_live xs) (f := fun p => some (p.1,p.2.unread xs))
    (g := some) (fun _ _ _ => rfl)
  rw [start_unread] at h
  exact h.trans (by cases ReleaseBatch.u32 xs <;> rfl)

end RegScript.CSource.Reader
