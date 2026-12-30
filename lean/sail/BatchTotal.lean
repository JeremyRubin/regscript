import BatchList

/-! Total status correspondence for BATCH scans. An initial ff is
invalid. An ff on a continuation ends a nonempty list. A marker
short-circuits the list before any subsequent ID can be read. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def listStatus (more : Bool) : Option (Result (List ReleaseBatch.Call)) → Nat
  | none => 0
  | some .marker => 2
  | some (.parsed [] _) => more.toNat
  | some (.parsed (_ :: _) _) => 1

private theorem prepend_status (more : Bool) (call : ReleaseBatch.Call)
    (result : Option (Result (List ReleaseBatch.Call))) :
    listStatus more (result.bind fun x => pure (prepend call x)) = listStatus true result := by
  cases result with
  | none => rfl
  | some value =>
    cases value with
    | marker => rfl
    | parsed cs rest => cases cs <;> rfl

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v : Registers} {pc d p table fuel take reader cursors k : Nat}
  {m : RAM} {bs arities memory : Bytes} {marks : Nat → Bool}
  {r : CSource.Reader} {more : Bool}

private theorem invalid (next : Next text domain s l v pc d fuel m .invalid) :
    ReturnedTo text domain s v pc 0 m := by
  obtain ⟨u, abi, status, hit⟩ := next
  exact ⟨_, u, m, abi, status, hit, fun _ _ _ => rfl⟩

private theorem terminator {count : Nat} {tail : Bytes} (small : count ≤ 255)
    (next : Next text domain s l v pc d fuel m (onWire more count (255 :: tail))) :
    ReturnedTo text domain s v pc more.toNat m := by
  cases more with
  | false =>
    have bound : ¬ (255 : UInt8).toNat < count := by change ¬ 255 < count; omega
    have bad : onWire false count (255 :: tail) = .invalid := by
      rw [onWire, decideId, if_neg (by decide), if_neg (by decide), if_neg bound]
    rw [bad] at next
    exact invalid next
  | true =>
    change Next text domain s l v pc d fuel m .complete at next
    obtain ⟨u, abi, status, hit⟩ := next
    exact ⟨_, u, m, abi, status, hit, fun _ _ _ => rfl⟩

/-- A non-terminating ID starts the same record in all three modes.
Both the validity check and the definition-order comparison are shared. -/
theorem ScanCode.one (code : ScanCode text l reader take) {id : UInt8} {len : Nat} {tail : Bytes}
    (scan : v 13 = 1) (stack : Mapped domain 176 (base v))
    (dir : Table domain v d p table m arities marks)
    (next : Next text domain s l v pc d fuel m (onWire more arities.length (id :: tail)))
    (input : Operands domain v d p len m tail) (bindings : Bindings domain v d cursors m)
    (ordinary : (more && id == 255) = false) :
    match record arities cursors (id :: tail) with
    | none => ReturnedTo text domain s v pc 0 m
    | some (call, after) => after <:+ tail ∧
      ∃ b, Scanned text domain s l v pc d (fuel+(45+151*call.arguments.length)) b (marks call.id) ∧
        Operands domain v d p len b after ∧ Outside v b m := by
  cases selected : arities[id.toNat]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp selected
    have bad : onWire more arities.length (id :: tail) = .invalid := by
      simp [onWire, decideId, ordinary, Nat.not_lt.mpr bound]
    rw [bad] at next
    have fail : record arities cursors (id :: tail) = none := by simp [record, selected]
    rw [fail]
    exact invalid next
  | some n =>
    have bound := (List.getElem?_eq_some_iff.mp selected).choose
    have choice : onWire more arities.length (id :: tail) = .routine id := by
      simp [onWire, decideId, ordinary, bound]
    rw [choice] at next
    cases parsed : readArgs cursors n.toNat tail with
    | none =>
      have fail : record arities cursors (id :: tail) = none := by simp [record, selected, parsed]
      rw [fail]
      obtain ⟨fields, _, _⟩ := dir.lookup id n selected
      exact (code.arguments scan fields next).reject code.args input stack scan
        bindings fields.field fields.value parsed
    | some pair =>
      obtain ⟨args, after⟩ := pair
      let call : ReleaseBatch.Call := ⟨id.toNat, args⟩
      have valid : record arities cursors (id :: tail) = some (call, after) := by
        simp [record, selected, parsed, call]
      rw [valid]
      exact ⟨args_suffix _ _ _ _ _ parsed, code.inspect scan stack dir next input valid bindings⟩

theorem ScanCode.total (code : ScanCode text l reader take)
    (batch : v 12 = 0x5d) (scan : v 13 = 1) (stack : Mapped domain 176 (base v))
    (live : r.Live memory (2^64-1))
    (dir : Table domain v d p table m arities marks)
    (next : Next text domain s l v pc d fuel m (onWire more arities.length bs))
    (input : Operands domain v d p r.len m (bs.drop 1)) (suffix : bs <:+ r.unread memory)
    (bindings : Bindings domain v d cursors m) (enough : bs.length ≤ k) :
    ReturnedTo text domain s v pc (listStatus more (ReleaseBatch.records arities cursors marks k bs)) m := by
  induction k generalizing fuel more m bs with
  | zero =>
    have empty : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bs
    exact invalid next
  | succ k ih =>
    cases bs with
    | nil => exact invalid next
    | cons id tail =>
      rw [ReleaseBatch.records]
      by_cases stop : id = 255
      · subst id
        rw [if_pos rfl]
        exact terminator dir.count.small next
      rw [if_neg stop]
      have step := code.one scan stack dir next input bindings (by simp [stop])
      cases valid : record arities cursors (id :: tail) with
      | none =>
        rw [valid] at step
        exact step
      | some pair =>
        obtain ⟨call, after⟩ := pair
        rw [valid] at step
        obtain ⟨short, b, outcome, data, same⟩ := step
        simp only [bind, Option.bind_some]
        unfold Scanned at outcome
        cases marked : marks call.id with
        | true =>
          rw [marked, if_neg (by simp)] at outcome
          obtain ⟨u, abi, result, hit⟩ := outcome
          exact ⟨_, u, b, abi, result, hit, same⟩
        | false =>
          rw [marked, if_pos ⟨batch, rfl⟩] at outcome
          obtain ⟨u, active, flag, again⟩ := outcome
          have wire := (record_suffix valid).trans suffix
          obtain ⟨a, decision, moreData, _, kept⟩ := active.next (more := true) again
            code.byte code.args.ids code.args.pop flag stack (dir.keep same).count data live wire
          have left : after.length ≤ k := by
            have := short.length_le
            simp only [List.length_cons] at enough
            omega
          have unchanged : Outside v a m := Outside.trans kept same
          have result := ih (dir.keep unchanged) decision moreData wire (bindings.keep unchanged) left
          rw [if_neg (by decide : ¬ false = true)]
          rw [prepend_status]
          exact result.before unchanged
def readStatus : Option (Result ReleaseBatch.Batch) → Nat
  | none => 0
  | some .marker => 2
  | some (.parsed _ _) => 1

theorem read_status (arities banks wire : Bytes) (marks : Nat → Bool) :
    readStatus (ReleaseBatch.read arities banks marks wire) =
      listStatus false (ReleaseBatch.records arities banks.length marks wire.length wire) := by
  unfold ReleaseBatch.read
  cases ReleaseBatch.records arities banks.length marks wire.length wire with
  | none => rfl
  | some result =>
    cases result with
    | marker => rfl
    | parsed cs rest => cases cs <;> rfl

/-- All input suffixes, including malformed lists and structural
markers. This is the fresh BATCH scan convention of rs_batch_visit. -/
def TotalScan (text : List Nat) (l : Site) : Prop :=
  ∀ {s : Cpu} {domain : Nat → Prop} {v : Registers} {m : RAM}
    {pc d p table : Nat} {memory arities banks : Bytes}
    {r : CSource.Reader} {marks : Nat → Bool},
    Ready s v (ptr (l.start-36)) → Covers s m domain → Batch.Call domain v m d pc →
    r.Live memory (2^64-1) → Operands domain v d p r.len m (r.unread memory) →
    v 12 = 0x5d → v 13 = 1 → v 14 = 0 →
    Table domain v d p table m arities marks → Bindings domain v d banks.length m →
    ReturnedTo text domain s v pc (readStatus (ReleaseBatch.read arities banks marks
      (r.unread memory))) m

theorem FromEntry.total (run : FromEntry text l)
    (code : ScanCode text l reader take) : TotalScan text l := by
  intro s domain v m pc d p table memory arities banks r marks
    entry ram h live data batch scan fresh dir bindings
  obtain ⟨a, next, input, same⟩ :=
    run.head (arities := arities) entry ram
      ⟨h, Or.inr (Or.inl batch), fun restore => by omega⟩ live data fresh dir.count
  rw [read_status]
  have ret := code.total batch scan h.stack live (dir.keep same) next input (List.suffix_refl _)
    (bindings.keep same) (Nat.le_refl _)
  exact ret.before same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
