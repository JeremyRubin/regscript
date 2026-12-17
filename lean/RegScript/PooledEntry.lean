import RegScript.Compute
import RegScript.CSourceFrontend

/-! The caller owns disjoint, backed C objects for the workspace, verifier,
witness, balance and result, with immutable witness bytes and a nonnull
authenticator. The transmitted length describes the actual validated transport
item. The initial balance comes from transaction admission. This module models
the observable return, balance and receipt for the pooled, declared-bank path.
The host supplies the result of authentication on the decoded span and control,
and the result of workspace finalization. The directory scan and opcode
execution have an explicit body interface. -/
namespace RegScript.PooledEntry

private def canonical (s : String) :=
  let s := (s.replace "(4294967295U)" "4294967295U").replace "(65535)" "65535"
  s.replace "__builtin___memset_chk(w->length, 0, RS_REGISTERS * sizeof (w->length[0]), __builtin_object_size(w->length, 0))"
    "memset(w->length, 0, RS_REGISTERS * sizeof (w->length[0]))"

/-- The checked source skeleton fixes short-circuit order and the branch
selected by the pooled ABI. The parameters carry the imported entry divisor
and decoded-to-physical expansion ratio into the translation below. -/
private structure Enter where
  divisor : Nat
  expansion : Nat

private def Enter.render (b : Enter) := r#"static _Bool verify_input(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count, size_t physical_program_bytes, const uint32_t *remaining_ticks, RsResult *result) {
    if (result)
        *result = (RsResult){0};
    if (w)
        w->error = RS_WORKSPACE_OK;
    if (!w || !v || !v->authenticate || !items || (count != 3 && count != 4))
        return 0;
    size_t physical = 1;
    for (size_t i = 0; i < count; ++i) {
        size_t n = items[i].len;
        if (n > RS_MAX_WITNESS || (n && !items[i].data))
            return 0;
        if (i == 1 && remaining_ticks)
            n = physical_program_bytes;
        if (n > RS_MAX_WITNESS)
            return 0;
        physical += n + (n < 253 ? 1U : n <= 65535 ? 3U : 5U);
        if (physical > RS_MAX_WITNESS)
            return 0;
    }
    RsSpan program = items[1], control = items[2], annex = {0};
    if (count == 4) {
        annex = items[3];
        if (!annex.len || annex.data[0] != 80)
            return 0;
    }
    if (control.len > 1 + 128 * 32 || control.len % 32 != 1 || (control.data[0] != (RS_FLAT_LEAF_VERSION | 1) && control.data[0] != (RS_ROUTINE_LEAF_VERSION | 1) && control.data[0] != (RS_REGISTER_LEAF_VERSION | 1)))
        return 0;
    _Bool declared = control.data[0] == (RS_REGISTER_LEAF_VERSION | 1);
    if (remaining_ticks && (!declared || *remaining_ticks > RS_TICKS_PER_CU * RS_BLOCK_COMPUTE_LIMIT || program.len > "# ++ toString b.expansion ++ r#" * physical))
        return 0;
    if (!v->authenticate(v->user, program, control, annex))
        return 0;
    Machine m = {.w = w, .v = v, .stream = {items[0], 0}, .site = 4294967295U, .free_head = 65535, .curve = {.id = 1, .width = 66}};
    _Bool routines = control.data[0] == (RS_ROUTINE_LEAF_VERSION | 1);
    _Bool valid;
    if (declared) {
        m.path_depth = (uint8_t)(control.len / 32);
        if (remaining_ticks) {
            m.result.remaining = *remaining_ticks;
        } else {
            uint32_t block = RS_BLOCK_COMPUTE_LIMIT;
            RsComputeInput input = {physical, &program};
            if (!rs_reserve_transaction(&block, &input, 1, &m.result.remaining))
                return 0;
        }
        valid = debit(&m, units(program.len, "# ++ toString b.divisor ++ r#")) && run_deque_program(&m, program);
    } else {
        m.result.remaining = 656U + 4U * (uint32_t)physical;
        Outcome status = routines ? COMPLETE : walk(&m, program, 1, ((void *)0));
        valid = status == SUCCESS_MARKER;
        if (status == COMPLETE) {
            memset(w->length, 0, RS_REGISTERS * sizeof (w->length[0]));
            valid = (routines ? run_routines(&m, program, physical) : walk(&m, program, 0, ((void *)0)) == COMPLETE) && !m.main_count && !m.alt_count && m.stream.pos == m.stream.bytes.len;
        }
    }
    if (!rs_workspace_finish(w) || !valid)
        return 0;
    if (result)
        *result = m.result;
    return 1;
}"#

open Lean Elab Term in
elab "pooledInput!" : term => do
  let src ← RegScript.CSource.clangDefinition "verify_input" (← getFileName)
  let b := Enter.mk 8 16
  unless canonical src == b.render do throwError "unsupported verify_input body in pooled path"
  elabTerm (← `(Enter.mk $(Lean.quote b.divisor) $(Lean.quote b.expansion))) none

private def enter : Enter := pooledInput!

private def publishLines (failedBalance : Nat) : List String := [
  r#"_Bool rs_verify_pooled(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count, size_t physical_program_bytes, uint32_t *remaining_ticks, RsResult *result) {"#,
  r#"    RsResult receipt;"#,
  r#"    if (result)"#,
  r#"        *result = (RsResult){0};"#,
  r#"    if (!remaining_ticks) {"#,
  r#"        if (w)"#,
  r#"            w->error = RS_WORKSPACE_OK;"#,
  r#"        return 0;"#,
  r#"    }"#,
  r#"    _Bool ok = verify_input(w, v, items, count, physical_program_bytes, remaining_ticks, &receipt);"#,
  r#"    *remaining_ticks = ok ? receipt.remaining : "# ++ toString failedBalance ++ r#";"#,
  r#"    if (ok && result)"#,
  r#"        *result = receipt;"#,
  r#"    return ok;"#,
  r#"}"#]

private def failedBalance : { n : Nat // cFunctionLines! "rs_verify_pooled" = publishLines n } :=
  ⟨0, by decide +kernel⟩

private def unitsBody (bias : Nat) := r#"static inline size_t units(size_t n, size_t width) {
    return (n + width - "# ++ toString bias ++ r#") / width;
}"#

private def unitBias : { n : Nat // cFunction! "units" = unitsBody n } := ⟨1, by decide +kernel⟩

private inductive DebitStmt where
  | rejectIfShort | subRemaining | addSpent | success

private def DebitStmt.render : DebitStmt → String
  | .rejectIfShort => "    if (n > m->result.remaining)\n        return 0;\n"
  | .subRemaining => "    m->result.remaining -= (uint32_t)n;\n"
  | .addSpent => "    m->result.spent += (uint32_t)n;\n"
  | .success => "    return 1;\n"

private def debitBody (stmts : List DebitStmt) :=
  "static inline _Bool debit(Machine *m, size_t n) {\n" ++ String.join (stmts.map DebitStmt.render) ++ "}"

private def debitProgram : { p : List DebitStmt // cFunction! "debit" = debitBody p } :=
  ⟨[.rejectIfShort, .subRemaining, .addSpent, .success], by decide +kernel⟩

private theorem resultSource : cFunction! "RsResult" = r#"struct {
    uint32_t spent;
    uint32_t remaining;
    uint32_t dispatches;
    uint32_t hash_calls;
    uint32_t hash_blocks;
}"# := rfl

private def maxWitness : Nat := cEnumValue! "RS_MAX_WITNESS"
private def limit : Nat := cEnumValue! "RS_BLOCK_COMPUTE_LIMIT"
private def ticksPerCU : Nat := cEnumValue! "RS_TICKS_PER_CU"
private def leaf : Nat := cEnumValue! "RS_REGISTER_LEAF_VERSION"

structure Input where
  stream : List UInt8
  decoded : List UInt8
  transmittedLength : Nat
  control : List UInt8
  annex : Option (List UInt8)

private def itemBytes (len : Nat) := len + if len < 253 then 1 else if len ≤ 65535 then 3 else 5

def Input.physical (e : Input) : Nat :=
  1 + itemBytes e.stream.length + itemBytes e.transmittedLength + itemBytes e.control.length +
    e.annex.elim 0 (fun a => itemBytes a.length)

/-- Three backed spans, or four with an annex. The C loop checks each
partial sum. For nonnegative sizes the final sum bounds every partial sum.
Each checked C addition is at most 8,000,005 on both supported size_t ABIs. -/
def Input.admissible (e : Input) (balance : UInt32) : Bool :=
  e.physical ≤ maxWitness && e.decoded.length ≤ maxWitness &&
    e.annex.all (fun a => a.head? == some 0x50) &&
    e.control.length ≤ 1+128*32 && e.control.length % 32 == 1 &&
    e.control.head? == some (leaf+1).toUInt8 &&
    balance.toNat ≤ ticksPerCU * limit && e.decoded.length ≤ enter.expansion * e.physical

structure Receipt where
  spent : UInt32 := 0
  remaining : UInt32 := 0
  dispatches : UInt32 := 0
  hashCalls : UInt32 := 0
  hashBlocks : UInt32 := 0
  deriving DecidableEq, Repr

private def runDebit (cost : Nat) : List DebitStmt → Receipt → Option Receipt
  | [], _ => none
  | .rejectIfShort :: rest, r =>
    if cost > r.remaining.toNat then none else runDebit cost rest r
  | .subRemaining :: rest, r => runDebit cost rest {r with remaining := r.remaining - cost.toUInt32}
  | .addSpent :: rest, r => runDebit cost rest {r with spent := r.spent + cost.toUInt32}
  | .success :: _, r => some r

/-- The aggregate initializer starts every receipt field at zero and then
sets remaining. The imported debit program performs the two uint32 stores. -/
def atEntry (decoded : Nat) (balance : UInt32) : Option Receipt :=
  let cost := (decoded + enter.divisor - unitBias.val) / enter.divisor
  runDebit cost debitProgram.val {remaining := balance}

theorem atEntry_eq (decoded : Nat) (balance : UInt32) :
    atEntry decoded balance =
      if Compute.entry decoded ≤ balance.toNat then
        some { spent := (Compute.entry decoded).toUInt32,
               remaining := balance - (Compute.entry decoded).toUInt32 } else none := by
  simp [atEntry, enter, Compute.entry, unitBias, runDebit, debitProgram]
  split <;> split <;> first | rfl | omega

/-- Exactness of the C size_t numerator and uint32 remaining/spent updates. -/
theorem entry_arithmetic {decoded : Nat} {balance : UInt32} {r : Receipt}
    (bounded : decoded ≤ maxWitness) (h : atEntry decoded balance = some r) :
    decoded + 8 < 2^32 ∧ r.spent.toNat = Compute.entry decoded ∧
      r.remaining.toNat + r.spent.toNat = balance.toNat := by
  rw [atEntry_eq] at h
  split at h
  next enough =>
    cases h
    have fits : Compute.entry decoded < 2^32 := by have := balance.toNat_lt; omega
    have conv := UInt32.toNat_ofNat_of_lt' fits
    have le : (Compute.entry decoded).toUInt32 ≤ balance := by
      simpa [UInt32.le_iff_toNat_le, conv] using enough
    change decoded ≤ 4000000 at bounded
    simp [UInt32.toNat_sub_of_le _ _ le, conv]
    omega
  next => contradiction

/-- The body receives the same decoded bytes and stream as authentication
and the freshly debited receipt. None represents a failed scan or execution.
Success-marker receipts are included. The finalizer's Boolean models its
result for this particular execution, including its storage backend. -/
structure Services where
  authenticate : List UInt8 → List UInt8 → Option (List UInt8) → Bool
  runDeque : Input → Receipt → Option Receipt
  finish : Bool

def verifyInput (e : Input) (balance : UInt32) (svc : Services) : Option Receipt := do
  guard (e.admissible balance)
  guard (svc.authenticate e.decoded e.control e.annex)
  let initial ← atEntry e.decoded.length balance
  let result ← svc.runDeque e initial
  guard svc.finish
  return result

/-- With a writable balance and result, failure publishes all-zero counters
even if the temporary machine spent ticks before failing. This observation
projects away finalizer effects on the workspace itself. -/
structure Observation where
  ok : Bool
  balance : UInt32
  result : Receipt
  deriving DecidableEq, Repr

def pooled (e : Input) (balance : UInt32) (svc : Services) : Observation :=
  match verifyInput e balance svc with
  | none => ⟨false, failedBalance.val.toUInt32, {}⟩
  | some receipt => ⟨true, receipt.remaining, receipt⟩

theorem failure_zero {e : Input} {balance : UInt32} {svc : Services}
    (failed : (pooled e balance svc).ok = false) :
    (pooled e balance svc).balance = 0 ∧ (pooled e balance svc).result = {} := by
  unfold pooled at *
  split at failed <;> rename_i h <;> simp_all [failedBalance]

/-- The public success return exposes the exact temporary receipt. The
short-circuit guards require authentication, a funded entry charge, a
successful body on precisely the updated counters and successful cleanup. -/
theorem success_iff (e : Input) (balance : UInt32) (svc : Services) (r : Receipt) :
    pooled e balance svc = ⟨true, r.remaining, r⟩ ↔
      e.admissible balance = true ∧ svc.authenticate e.decoded e.control e.annex = true ∧
      ∃ initial, atEntry e.decoded.length balance = some initial ∧
        svc.runDeque e initial = some r ∧ svc.finish = true := by
  unfold pooled verifyInput
  cases hg : e.admissible balance <;>
    cases ha : svc.authenticate e.decoded e.control e.annex <;>
    simp_all [guard, pure, bind, failure]
  cases he : atEntry e.decoded.length balance <;> simp_all
  rename_i initial
  cases hb : svc.runDeque e initial <;> simp_all
  cases svc.finish <;> simp_all

/-- Independent of the outcome of authentication, finalization, or any
possible body, less than the entry charge cannot publish success. -/
theorem insufficient_entry_zero (e : Input) (balance : UInt32) (svc : Services)
    (short : balance.toNat < Compute.entry e.decoded.length) :
    pooled e balance svc = ⟨false, 0, {}⟩ := by
  have unpaid : atEntry e.decoded.length balance = none := by
    rw [atEntry_eq, if_neg (by omega)]
  cases framed : e.admissible balance <;>
    cases auth : svc.authenticate e.decoded e.control e.annex <;>
    simp [pooled, verifyInput, unpaid, framed, auth, guard, failure, bind, pure, failedBalance]

/-- Body assumption for an arbitrary successful scan/execution. Its trace can
include charges from skipped-branch scanning, bank initialization or a
success marker. The entry debit has already occurred. -/
def BodyAccounts (svc : Services) (cost : Input → Receipt → Nat) : Prop :=
  ∀ e initial r, svc.runDeque e initial = some r →
    r.spent.toNat = initial.spent.toNat + cost e initial ∧
    r.remaining.toNat + cost e initial = initial.remaining.toNat

/-- Under body accounting, an accepted input consumes exactly entry plus
body ticks from the transaction. Any unaffordable entry fails before the body. -/
theorem success_accounting {e : Input} {balance : UInt32} {svc : Services} {r : Receipt}
    {cost : Input → Receipt → Nat} (body : BodyAccounts svc cost)
    (success : pooled e balance svc = ⟨true, r.remaining, r⟩) :
    ∃ initial, r.spent.toNat = Compute.entry e.decoded.length + cost e initial ∧
      (pooled e balance svc).balance.toNat + r.spent.toNat = balance.toNat := by
  obtain ⟨framed, _, initial, paidOk, ran, _⟩ := (success_iff e balance svc r).mp success
  have bounded : e.decoded.length ≤ maxWitness := by
    simp [Input.admissible] at framed
    grind
  have ⟨_, entry, left⟩ := entry_arithmetic bounded paidOk
  obtain ⟨spent, remaining⟩ := body e initial r ran
  rw [success]
  exact ⟨initial, by omega, by simpa using (show r.remaining.toNat + r.spent.toNat = balance.toNat by omega)⟩

end RegScript.PooledEntry
