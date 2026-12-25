import BatchTotal

/-! CLOBBER and an admitted RESTORE scan one record, with no
continuation byte. A forbidden RESTORE rejects before the ID. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def directStatus (marks : Nat → Bool) : Option (ReleaseBatch.Call × Bytes) → Nat
  | none => 0
  | some (call, _) => (marks call.id).toNat + 1

def directTail (marks : Nat → Bool) : Option (ReleaseBatch.Call × Bytes) → Option Bytes
  | none => none
  | some (call, rest) => if marks call.id then none else some rest

/-- A continuing scan must leave the reader on the parser's exact
suffix. On rejection or a marker the caller does not read it again. -/
def ScanReturn (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len status : Nat) (tail : Option Bytes) (m : RAM) : Prop :=
  ∃ fuel u a, Preserved v u ∧ u 10 = status ∧ Link.AtPC text domain s fuel pc u a ∧
    Outside v a m ∧ ∀ rest, tail = some rest → Verifier.OperandReader (v 11) p len a rest

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v : Registers} {pc d p len table fuel take reader cursors : Nat}
  {m : RAM} {bs arities memory : Bytes} {marks : Nat → Bool}
  {r : CSource.Reader}

theorem ReturnedTo.stop {status : Nat} (ret : ReturnedTo text domain s v pc status m) (p len : Nat) :
    ScanReturn text domain s v pc p len status none m := by
  obtain ⟨fuel, t, a, kept, result, done, outside⟩ := ret
  exact ⟨fuel, t, a, kept, result, done, outside, fun _ h => nomatch h⟩

theorem ScanCode.single (code : ScanCode text l reader take)
    (single : v 12 ≠ 0x5d) (scan : v 13 = 1) (stack : Mapped domain 176 (base v))
    (dir : Table domain v d p table m arities marks)
    (next : Next text domain s l v pc d fuel m (onWire false arities.length bs))
    (input : Operands domain v d p len m (bs.drop 1)) (bindings : Bindings domain v d cursors m) :
    ScanReturn text domain s v pc p len (directStatus marks (record arities cursors bs))
      (directTail marks (record arities cursors bs)) m := by
  cases bs with
  | nil =>
    change Next text domain s l v pc d fuel m .invalid at next
    obtain ⟨u, abi, result, hit⟩ := next
    exact ⟨_, u, m, abi, result, hit, (fun _ _ _ => rfl), fun _ h => nomatch h⟩
  | cons id tail =>
    have step := code.one scan stack dir next input bindings rfl
    cases valid : record arities cursors (id :: tail) with
    | none =>
      rw [valid] at step
      exact step.stop p len
    | some pair =>
      obtain ⟨call, after⟩ := pair
      rw [valid] at step
      obtain ⟨_, b, outcome, suffix, same⟩ := step
      rw [Scanned, if_neg (fun h => single h.1)] at outcome
      obtain ⟨u, abi, status, hit⟩ := outcome
      refine ⟨_, u, b, abi, status, hit, same, ?_⟩
      intro rest eq
      simp only [directTail] at eq
      split at eq
      · contradiction
      cases eq
      exact suffix.reader

theorem FromEntry.single (run : FromEntry text l) (code : ScanCode text l reader take)
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) (live : r.Live memory (2^64-1))
    (data : Operands domain v d p r.len m (r.unread memory))
    (single : v 12 ≠ 0x5d) (scan : v 13 = 1) (fresh : v 14 = 0)
    (dir : Table domain v d p table m arities marks) (bindings : Bindings domain v d cursors m) :
    ScanReturn text domain s v pc p r.len
      (directStatus marks (record arities cursors (r.unread memory)))
      (directTail marks (record arities cursors (r.unread memory))) m := by
  obtain ⟨a, next, input, same⟩ := run.head (arities := arities) entry ram h live data fresh dir.count
  obtain ⟨cost, u, z, abi, result, hit, kept, suffix⟩ :=
    code.single single scan h.stack (dir.keep same) next input (bindings.keep same)
  exact ⟨cost, u, z, abi, result, hit, kept.trans same, suffix⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
