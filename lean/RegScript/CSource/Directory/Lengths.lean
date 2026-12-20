import RegScript.CSource.Directory.Routines
import RegScript.ReleaseDirectory
import RegScript.CSource.Memory.Input

namespace RegScript.CSource.DequeRoutines
open ReleaseDirectory

/-- The first loop writes one length per iteration. The second loop
can start only after every length, including all aliases, was checked. -/
def sizes (p : Plan) (read : σ → Option (Nat × σ)) : Nat → Nat → σ → Option (List Nat × σ)
  | 0, _, wire => some ([], wire)
  | n+1, index, wire => do
    let (size, wire) ← read wire
    guard (p.rejectZero index = false ∨ size ≠ 0)
    let (tail, rest) ← sizes p read n (index+1) wire
    return (size :: tail, rest)

/-- Before scanning a body, C must have read its entire length table.
A zero first entry fails at that read, even when later data is missing. -/
theorem sizes_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (n index : Nat) {f : List Nat × Reader → Option α} {g : List Nat × Wire → Option α}
    (step : ∀ ns next, Reader.Live next memory sizeMax → next.toSpan = r.toSpan →
      f (ns,next) = g (ns,next.wire memory)) :
    (sizes plan (Reader.word? memory) n index r >>= f) =
      (sizes plan Header.readU32 n index (r.wire memory) >>= g) := by
  induction n generalizing index r f g with
  | zero => exact step [] r live rfl
  | succ n ih =>
    rw [sizes,sizes]
    simp only [bind,Option.bind_assoc]
    apply Reader.word_bind live
    intro size t valid span
    dsimp only
    by_cases ok : plan.rejectZero index = false ∨ size ≠ 0
    · simp only [guard,ok,↓reduceIte,pure,Option.bind_some]
      apply ih valid (index+1)
      intro ns next h same
      exact step (size::ns) next h (same.trans span)
    · simp [guard,ok,failure]

private theorem plan_eq : plan = (decode RestrictedC.Verifier.Batch.importedDefinitions).get decoded := by
  apply Option.some.inj
  rw [← round_trip,Option.some_get,RestrictedC.Verifier.Batch.deque_definitions_source]

theorem reject_eq (index : Nat) : plan.rejectZero index = false ↔ index ≠ 0 := by
  rw [plan_eq]
  change (index == 0) = false ↔ _
  simp

theorem limit_eq : plan.limit = 255 := by rw [plan_eq]; rfl
theorem lookback_eq : plan.lookback = 1 := by rw [plan_eq]; rfl

theorem later_sizes (read : Read) (n index : Nat) (wire : Wire) (later : 0 < index) :
    sizes plan read n index wire = lengths read n wire := by
  induction n generalizing index wire with
  | zero => rfl
  | succ n ih =>
    simp [sizes, lengths, guard, reject_eq, Nat.ne_of_gt later, ih _ _ (Nat.lt_succ_of_lt later)]

theorem sizes_length {read : Read} {count start : Nat} {wire tail : Wire} {ns : List Nat}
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
theorem alias_safe {read : Read} {count i : Nat} {wire tail : Wire} {ns : List Nat}
    (fits : count ≤ plan.limit) (parsed : sizes plan read count 0 wire = some (ns, tail))
    (alias : ns[i]? = some 0) :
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
      simp [*] at alias
  rw [limit_eq] at fits
  rw [lookback_eq]
  omega

end RegScript.CSource.DequeRoutines
