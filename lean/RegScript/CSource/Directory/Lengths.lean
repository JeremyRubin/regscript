import RegScript.CSource.Directory.Routines
import RegScript.ReleaseDirectory

namespace RegScript.CSource.DequeRoutines
open ReleaseDirectory

/-- The first loop writes one length per iteration. The second loop
can start only after every length, including all aliases, was checked. -/
def sizes (p : Plan) (read : Read) : Nat → Nat → Wire → Option (List Nat × Wire)
  | 0, _, wire => some ([], wire)
  | n+1, index, wire => do
    let (size, wire) ← read wire
    guard (p.rejectZero index = false ∨ size ≠ 0)
    let (tail, rest) ← sizes p read n (index+1) wire
    return (size :: tail, rest)

theorem reject_eq (index : Nat) : plan.rejectZero index = false ↔ index ≠ 0 := by
  change (index == 0) = false ↔ _
  simp

theorem limit_eq : plan.limit = 255 := by rfl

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
  rw [show plan.lookback = 1 from rfl]
  omega

end RegScript.CSource.DequeRoutines
