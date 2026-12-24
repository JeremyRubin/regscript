import BatchTable

/-! A successful scan over any number of literal-only BATCH records,
including the final ff and return through the original frame. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def AllLiteral (calls : List ReleaseBatch.Call) :=
  ∀ call ∈ calls, ∃ values : List Bytes, call.arguments = values.map Arg.literal

/-- Include the terminating ID read and the return. The upper bound
charges each routine ID once, even when the arity is zero. -/
def scanSteps : List ReleaseBatch.Call → Nat
  | [] => 43
  | c :: cs => (48 + 151*c.arguments.length) + scanSteps cs

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v : Registers} {pc d p table fuel take reader cursors k : Nat}
  {m : RAM} {bs rest arities memory : Bytes} {marks : Nat → Bool}
  {r : CSource.Reader} {more : Bool} {calls : List ReleaseBatch.Call}

theorem ScanCode.records (code : ScanCode text l reader take)
    (batch : v 12 = 0x5d) (scan : v 13 = 1) (stack : Mapped domain 176 (base v))
    (live : r.Live memory (2^64-1))
    (dir : Table domain v d p table m arities marks)
    (next : Next text domain s l v pc d fuel m (onWire more arities.length bs))
    (input : Operands domain v d p r.len m (bs.drop 1)) (suffix : bs <:+ r.unread memory)
    (first : calls = [] → more = true) (plain : AllLiteral calls)
    (parsed : ReleaseBatch.records arities cursors marks k bs = some (.parsed calls rest)) :
    ∃ u a, Preserved v u ∧ u 10 = 1 ∧
      Link.AtPC text domain s (fuel + scanSteps calls) pc u a ∧
      Operands domain v d p r.len a rest ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i := by
  induction k generalizing fuel more m bs calls with
  | zero => cases bs <;> contradiction
  | succ k ih =>
    cases bs with
    | nil => contradiction
    | cons id tail =>
      rw [ReleaseBatch.records] at parsed
      split at parsed
      · rename_i stop
        cases parsed
        rw [stop, first rfl] at next
        change Next text domain s l v pc d fuel m .complete at next
        obtain ⟨u, abi, status, hit⟩ := next
        exact ⟨u, m, abi, status, hit, input, fun _ _ _ => rfl⟩
      rename_i ordinary
      simp only [bind, Option.bind_eq_some_iff, Prod.exists] at parsed
      obtain ⟨call, after, valid, remaining⟩ := parsed
      split at remaining
      · cases remaining
      rename_i normal
      obtain ⟨result, read, done⟩ := Option.bind_eq_some_iff.mp remaining
      cases result with
      | marker => cases done
      | parsed cs final =>
        cases done
        have bound : id.toNat < arities.length := by
          by_cases bound : id.toNat < arities.length
          · exact bound
          have absent : arities[id.toNat]? = none := List.getElem?_eq_none (by omega)
          simp [record, absent] at valid
        have choice : onWire more arities.length (id :: tail) = .routine id := by
          simp [onWire, decideId, ordinary, bound]
        rw [choice] at next
        have earlier : marks call.id = false := by simpa using normal
        obtain ⟨u, b, active, flag, again, args, same⟩ :=
          code.visit batch scan stack dir next (bs := tail) input valid
            (plain call (by simp)) earlier
        have afterWire := (record_suffix valid).trans suffix
        obtain ⟨a, decision, data, _, kept⟩ := active.next (more := true) again code.byte
          code.args.ids code.args.pop flag stack (dir.keep same).count args live afterWire
        have restPlain : AllLiteral cs := fun c mem => plain c (List.mem_cons_of_mem _ mem)
        obtain ⟨t, z, saved, status, hit, final, holds⟩ :=
          ih ((dir.keep same).keep kept) decision data afterWire (fun _ => rfl) restPlain read
        rw [scanSteps, ← Nat.add_assoc]
        exact ⟨t, z, saved, status, hit, final, fun i sp rd =>
          (holds i sp rd).trans ((kept i sp rd).trans (same i sp rd))⟩

/-- Start at batch_visit on a fresh BATCH scan. The successful
release parse includes at least one record and the terminator. -/
theorem FromEntry.literalBatch (run : FromEntry text l)
    (code : ScanCode text l reader take) {banks : Bytes} {b : ReleaseBatch.Batch}
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : Batch.Call domain v m d pc) (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p arities.length false)
    (batch : v 12 = 0x5d) (scan : v 13 = 1)
    (dir : Table domain v d p table m arities marks)
    (parsed : ReleaseBatch.read arities banks marks (r.unread memory) = some (.parsed b rest))
    (plain : AllLiteral b.records) :
    ∃ u a, Preserved v u ∧ u 10 = 1 ∧
      Link.AtPC text domain s (36 + scanSteps b.records) pc u a ∧
      Operands domain v d p r.len a rest ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i := by
  have first : First domain v m d pc :=
    ⟨h, Or.inr (Or.inl batch), fun restore => by omega⟩
  obtain ⟨_, _, nonempty, records⟩ := read_records parsed
  obtain ⟨a, done, pos, same⟩ := run entry ram first sep arg
  have steps : guardSteps v = 0 := by unfold guardSteps; rw [if_neg (by omega)]
  have next : Next text domain s l v pc d 36 a (onWire false arities.length (r.unread memory)) := by
    cases choice : onWire false arities.length (r.unread memory) with
    | invalid | complete =>
      rw [choice, FirstOutcome, steps] at done
      exact done
    | routine id =>
      rw [choice, FirstOutcome, steps] at done
      obtain ⟨_, w, value, state, _, hit⟩ := done
      exact ⟨w, state, value, hit⟩
  have input : Operands domain v d p r.len a ((r.unread memory).drop 1) := by
    cases wire : r.unread memory with
    | nil => rw [wire] at records; contradiction
    | cons id tail =>
      rw [wire] at pos
      exact arg.operands sep wire (by simpa using pos) same
  obtain ⟨u, z, saved, status, hit, suffix, kept⟩ :=
    code.records batch scan h.stack arg.live (dir.keep same) next input (List.suffix_refl _)
      (fun empty => (nonempty empty).elim) plain records
  exact ⟨u, z, saved, status, hit, suffix,
    fun i sp rd => (kept i sp rd).trans (same i sp rd)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
