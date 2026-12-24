import RegScript.CSource.Directory.Routines
import RegScript.CSource.Directory.Descriptor

namespace RegScript.CSource.DequeRoutines
open ReleaseDirectory

/-- The first pass checks the lengths and the independent signatures
of all IDs before taking a single body span. -/
def sizes (p : Plan) (read : σ → Option (Descriptor × σ)) :
    Nat → Nat → σ → Option (List Descriptor × σ)
  | 0, _, wire => some ([], wire)
  | n+1, index, wire => do
    let (entry, wire) ← read wire
    guard (p.rejectZero index = false ∨ entry.size ≠ 0)
    let (tail, rest) ← sizes p read n (index+1) wire
    return (entry :: tail, rest)

theorem sizes_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (n index : Nat) {f : List Descriptor × Reader → Option α} {g : List Descriptor × Wire → Option α}
    (step : ∀ ns next, Reader.Live next memory sizeMax → next.toSpan = r.toSpan →
      f (ns,next) = g (ns,next.wire memory)) :
    (sizes plan (readDescriptor memory) n index r >>= f) =
      (sizes plan (descriptor Header.readU32 octet) n index (r.wire memory) >>= g) := by
  induction n generalizing index r f g with
  | zero => exact step [] r live rfl
  | succ n ih =>
    rw [sizes,sizes]
    simp only [bind,Option.bind_assoc]
    apply descriptor_bind live
    intro e t valid span
    dsimp only
    by_cases ok : plan.rejectZero index = false ∨ e.size ≠ 0
    · simp only [guard,ok,↓reduceIte,pure,Option.bind_some]
      apply ih valid (index+1)
      intro ns next h same
      exact step (e::ns) next h (same.trans span)
    · simp [guard,ok,failure]

private theorem plan_eq : plan = ⟨RestrictedC.Verifier.Batch.maxRoutines,
    fun j => j == 0, RestrictedC.Verifier.Batch.directory.lookback⟩ := by
  apply Option.some.inj
  rw [← round_trip,decode_definitions _ rfl]

theorem reject_eq (index : Nat) : plan.rejectZero index = false ↔ index ≠ 0 := by
  rw [plan_eq]
  change (index == 0) = false ↔ _
  simp

theorem limit_eq : plan.limit = 255 := by rw [plan_eq]; rfl
theorem lookback_eq : plan.lookback = 1 := by rw [plan_eq]; rfl

theorem later_sizes (read : Wire → Option (Descriptor × Wire)) (n index : Nat) (wire : Wire) (later : 0 < index) :
    sizes plan read n index wire = lengths read n wire := by
  induction n generalizing index wire with
  | zero => rfl
  | succ n ih =>
    simp [sizes, lengths, guard, reject_eq, Nat.ne_of_gt later, ih _ _ (Nat.lt_succ_of_lt later)]

theorem sizes_length {read : Wire → Option (Descriptor × Wire)} {count start : Nat} {wire tail : Wire} {ns : List Descriptor}
    (parsed : sizes plan read count start wire = some (ns, tail)) : ns.length = count := by
  induction count generalizing start wire ns with
  | zero =>
    simp [sizes] at parsed
    simp [← parsed.1]
  | succ count ih =>
    simp only [sizes, bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨⟨_,_⟩,_,_,_,⟨⟨xs,_⟩,ok,h⟩⟩ := parsed
    cases Option.some.inj h
    simp [ih ok]

/-- Every alias index is in bounds and strictly follows its source.
This also rules out unsigned wrap in i - lookback before the load. -/
theorem alias_safe {read : Wire → Option (Descriptor × Wire)} {count i : Nat} {wire tail : Wire} {ns : List Descriptor}
    (fits : count ≤ plan.limit) (parsed : sizes plan read count 0 wire = some (ns, tail))
    {entry : Descriptor} (alias : ns[i]? = some entry) (zero : entry.size = 0) :
    plan.lookback ≤ i ∧ i - plan.lookback < i ∧ i < count ∧ count ≤ 255 := by
  have n := sizes_length parsed
  have bound : i < ns.length := (List.getElem?_eq_some_iff.mp alias).choose
  have positive : i ≠ 0 := by
    rintro rfl
    cases count with
    | zero => omega
    | succ count =>
      simp only [sizes, bind, Option.bind_eq_some_iff, reject_eq] at parsed
      obtain ⟨⟨k,_⟩,_,_,ok,⟨_,_,h⟩⟩ := parsed
      cases Option.some.inj h
      simp [guard] at ok
      simp at alias
      subst entry
      exact ok zero
  rw [limit_eq] at fits
  rw [lookback_eq]
  omega

end RegScript.CSource.DequeRoutines
