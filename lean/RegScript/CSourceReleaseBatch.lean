import RegScript.ReleaseBatch

namespace RegScript.ReleaseBatch

open Lean Elab Term

private def batchargumentSource := r#"static _Bool batch_argument(Machine *m, Reader *r, RsSpan banks, unsigned int reg, _Bool scan) {
    uint8_t source;
    uint32_t n;
    if (!rs_byte(r, &source) || source > banks.len || !rs_uleb32(r, &n))
        return 0;
    RsSpan value;
    if (source == 0) {
        if (n > RS_VALUE_BYTES || !rs_take(r, n, &value))
            return 0;
    } else if (!scan) {
        unsigned int slot = source - 1;
        uint8_t *cursor = m->deques->ages + sizeof(uint32_t) * slot;
        uint32_t previous;
        memcpy(&previous, cursor, sizeof (previous));
        int64_t delta = n >> 1;
        if (n & 1)
            delta = -delta - 1;
        int64_t age = previous + delta;
        if (age < 0 || !rs_deque_peek(m->deques, banks.data[slot], (uint64_t)age, &value))
            return 0;
        previous = (uint32_t)age;
        memcpy(cursor, &previous, sizeof (previous));
    }
    return scan || (debit(m, 1 + units(value.len, 8)) && rs_write_value(m, reg, value));
}"#

private def batchvisitSource := r#"static _Bool batch_visit(Machine *m, const WalkState *s, RsSpan arities, RsSpan banks, RsSpan payload, _Bool scan) {
    Reader r = {payload, 0};
    while (r.pos < payload.len)
        {
            uint32_t id;
            if (!rs_uleb32(&r, &id) || id >= arities.len)
                return 0;
            if (!scan) {
                if (!debit(m, 1))
                    return 0;
                ++m->result.dispatches;
            }
            for (unsigned int i = 0; i < arities.data[id]; ++i)
                if (!batch_argument(m, &r, banks, i, scan))
                    return 0;
            if (!scan && !call_deque_routine(m, &m->deques->routines[id], s->depth + 1, s->loops + 1))
                return 0;
        }
    return 1;
}"#

private def dequebatchSource (maxCursors : String) := r#"static _Bool deque_batch(Machine *m, WalkState *s, _Bool scan) {
    Deques *d = m->deques;
    Reader *r = &s->reader;
    uint32_t length, cursors;
    uint8_t last;
    RsSpan arities, banks, payload;
    if (!rs_byte(r, &last) || !rs_uleb32(r, &length) || !length || !rs_take(r, d->routine_count, &arities) || !rs_uleb32(r, &cursors) || cursors > "# ++ maxCursors ++ r#" || !rs_take(r, cursors, &banks) || !rs_take(r, length, &payload))
        return 0;
    if (scan) {
        if (cursors > (RS_DEQUE_BYTES - d->bank_bytes) / sizeof(uint32_t))
            return 0;
        for (size_t i = 0; i < arities.len; ++i)
            if (arities.data[i] > RS_REGISTERS)
                return 0;
        for (size_t i = 0; i < banks.len; ++i)
            if (banks.data[i] >= d->count)
                return 0;
        if (cursors > d->max_cursors)
            d->max_cursors = cursors;
        return batch_visit(m, s, arities, banks, payload, 1);
    }
    if (!debit(m, units(arities.len + banks.len, 8)))
        return 0;
    _Bool in_loop = m->in_loop;
    uint8_t ordinal = m->ordinal;
    size_t cursor_bytes = sizeof(uint32_t) * cursors;
    m->in_loop = 1;
    for (unsigned int i = 0; i <= last; ++i) {
        m->ordinal = (uint8_t)i;
        if (!debit(m, units(cursor_bytes, 8)))
            return 0;
        if (cursors)
            memset(d->ages, 0, cursor_bytes);
        if (!batch_visit(m, s, arities, banks, payload, 0))
            return 0;
    }
    m->in_loop = in_loop;
    m->ordinal = ordinal;
    return 1;
}"#

/-- The recognized three-function implementation reads canonical wire fields,
interleaves operand loads with writes and dispatches, and resets uint32 cursors
at the beginning of each visit. Peek returns only live, arena-resident indices,
so storing a successful age back into uint32 is exact. -/
def scannedReplay (e : Effects σ) (routines banks free : Nat) (wire : Bytes) (st : σ) :
    Option (σ × Bytes) := do
  let (raw, rest) ← readRaw routines wire
  guard (raw.banks.length ≤ free / 4)
  guard (raw.arities.all (fun b => b.toNat ≤ 15))
  guard (raw.banks.all (fun b => b.toNat < banks))
  let _ ← records raw.arities raw.banks.length raw.payload.length raw.payload
  return (← replay e raw.arities raw.banks raw.payload raw.visits st, rest)

elab "cBatchReplay!" : term => do
  let file ← getFileName
  let load (name : String) := RegScript.CSource.clangDefinition name file "verify.c"
    #["-D_FORTIFY_SOURCE=0"]
  let batch ← load "deque_batch"
  unless (← load "batch_argument") == batchargumentSource &&
      (← load "batch_visit") == batchvisitSource &&
      ["255", "(255)"].any (fun limit => batch == dequebatchSource limit) do
    throwError "unsupported batch cursor, dispatch or visit declaration"
  elabTerm (← `(scannedReplay)) none

/-- For every instruction suffix and VM state, the C-style two-pass batch
handler has exactly the decoded semantics' acceptance, remaining code and
resulting state. Its enclosing walker supplies the live frame depths and
restores the outer ordinal. The callbacks implement the shared register
and bank storage and the execution of the chosen routine. -/
theorem native_eq (e : Effects σ) (routines banks free : Nat) (wire : Bytes) (st : σ) :
    cBatchReplay! e routines banks free wire st = (do
      let (b, rest) ← read routines banks free wire
      return (← execute e b st, rest)) := by
  unfold scannedReplay read
  cases rr : readRaw routines wire with
  | none => rfl
  | some pair =>
    obtain ⟨raw, rest⟩ := pair
    have room : raw.banks.length ≤ free/4 ↔ 4*raw.banks.length ≤ free := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), Nat.mul_comm]
    simp only [bind, Option.bind_some, Raw.decode, room]
    by_cases sizeOK : 4*raw.banks.length ≤ free <;>
      by_cases aritiesOK : raw.arities.all (fun b => decide (b.toNat ≤ 15)) <;>
      by_cases idsOK : raw.banks.all (fun b => decide (b.toNat < banks)) <;>
      simp [guard, sizeOK, aritiesOK, idsOK, failure]
    cases parsed : records raw.arities raw.banks.length raw.payload.length raw.payload with
    | none => rfl
    | some schedule =>
      let b : Batch := ⟨raw.visits, raw.banks, raw.arities, schedule⟩
      have eq := replay_eq e b raw.payload st parsed
      simpa [b] using congrArg (fun x : Option σ => x.bind (fun t => some (t, rest))) eq

end RegScript.ReleaseBatch
