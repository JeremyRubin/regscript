import BatchEntry
import RegScript.ReleaseBatch

/-! Relate the three exits from the ID decision to the release parser.
An initial ff fails even though records accepts it as an empty suffix.
A valid index only selects an arity. Its arguments can still fail. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId CSource ReleaseBatch

def Selection (arities wire : ReleaseBatch.Bytes) (more : Bool) : Decision → Prop
  | .invalid => ∀ (banks : ReleaseBatch.Bytes) marker,
      if more then ∀ fuel, records arities banks.length marker fuel wire = none
      else record arities banks.length wire = none ∧ ReleaseBatch.read arities banks marker wire = none
  | .complete => more = true ∧ ∃ tail, wire = 255 :: tail ∧
      ∀ cursors marker fuel,
        records arities cursors marker (fuel+1) wire = some (.parsed [] tail)
  | .routine id => ∃ (n : UInt8) (tail : ReleaseBatch.Bytes), wire = id :: tail ∧ arities[id.toNat]? = some n ∧
      ∀ cursors, record arities cursors wire = do
        let (args, rest) ← readArgs cursors n.toNat tail
        return (⟨id.toNat, args⟩, rest)

theorem selection (arities wire : ReleaseBatch.Bytes) (more : Bool) :
    Selection arities wire more (onWire more arities.length wire) := by
  cases wire with
  | nil =>
    intro banks marker
    cases more <;> simp [ReleaseBatch.read, records, record]
  | cons id tail =>
    simp only [onWire, decideId, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i stop
      obtain ⟨rfl, eq⟩ := Bool.and_eq_true _ _ |>.mp stop
      have endId : id = 255 := beq_iff_eq.mp eq
      subst id
      exact ⟨rfl, tail, rfl, fun _ _ _ => by simp [records]⟩
    · rename_i notStop
      split
      · rename_i valid
        have found := List.getElem?_eq_getElem valid
        exact ⟨arities[id.toNat], tail, rfl, found, fun _ => by simp [record, found]⟩
      · rename_i invalid
        have missing : arities[id.toNat]? = none := List.getElem?_eq_none (by omega)
        intro banks marker
        cases more with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp [record, missing], ?_⟩
          by_cases stop : id = 255
          · simp [ReleaseBatch.read, records, ReleaseBatch.finish, stop]
          · simp [ReleaseBatch.read, record, records, stop, missing]
        | true =>
          have ne : id ≠ 255 := by simpa using notStop
          simp only [↓reduceIte]
          intro fuel
          cases fuel <;> simp [records, ne, record, missing]

/-- Instantiate the entry theorem with the actual arity directory.
The selection and machine outcome refer to exactly the same decision. -/
theorem FromEntry.parse {text : List Nat} {l : Site} (run : FromEntry text l)
    {s : Cpu} {v : Registers} {m : RAM} {domain : Nat → Prop}
    {memory arities : ReleaseBatch.Bytes} {r : Reader} {pc p d : Nat} {more : Bool}
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p arities.length more) :
    ∃ choice a, Selection arities (r.unread memory) more choice ∧
      FirstOutcome text domain s l v pc d arities.length a choice ∧
      readLE a 8 (v 11+16) = r.pos + min 1 (r.unread memory).length ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i := by
  obtain ⟨a, result⟩ := run entry ram h sep arg
  exact ⟨_, a, selection _ _ _, result⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
