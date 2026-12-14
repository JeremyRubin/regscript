import RegScript.CSourceLookbackScanReader
import RegScript.CSourceScanHeader

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)

private def scannerSources (file : String) :
    IO (List String × List String × (String × String × String)) :=
  withExperimentalInterpreter file fun interpreter => do
    let flags := #["-D_FORTIFY_SOURCE=0"]
    let shared := ["skip_literal", "skip_vector", "scan_base", "requires_zero_destination",
      "scan_policy", "enter_branch", "walk_step"]
    let read name := clangDefinition name file (interpreter / "verify.c").toString flags
    let readBase name := clangDefinition name file "verify.c" flags
    let sharedExperimental ← shared.mapM read
    let sharedBase ← shared.mapM readBase
    let compact ← clangDefinition "rs_compact" file (interpreter / "memory.c").toString flags
    let baseCompact ← clangDefinition "rs_compact" file "memory.c" flags
    return (compact :: sharedExperimental, baseCompact :: sharedBase,
      (← read "walk_header", ← read "start_walk", ← read "walk"))

local elab "lookbackScannerSources!" : term => do
  let definitions ← scannerSources (← Lean.getFileName)
  return Lean.toExpr definitions

private def declarations : List String × List String × (String × String × String) :=
  lookbackScannerSources!

/-- The reader calls in the shared scanner helpers and the control flow
in walk_step have the same compiled source as the base verifier. -/
theorem scan_helpers_source : declarations.1 = declarations.2.1 := rfl

theorem scan_driver_source : (declarations.2.2.2.1, declarations.2.2.2.2) =
    (r#"static inline void start_walk(WalkState *s, RsSpan program, RsCodeSource *code) {
    s->reader = (Reader){program, 0, code};
    s->depth = s->loops = 0;
}"#, r#"static Outcome walk(Machine *m, RsSpan program, _Bool scan, Layout *layout) {
    WalkState s;
    start_walk(&s, program, m->code_source);
    Outcome outcome;
    do {
        outcome = walk_step(m, program, scan, layout, &s);
    } while (outcome == WALK_MORE);
    return outcome;
}"#) := rfl

theorem scan_header_source : declarations.2.2.1 =
    r#"static inline Outcome walk_header(Machine *m, RsSpan program, _Bool scan, Layout *layout, WalkState *s) {
    Reader *r = &s->reader;
    uint8_t header;
    if (!rs_byte(r, &header))
        return INVALID;
    unsigned int op = header >> 4, dst = header & 15;
    if (op == 2 || op == 8 || op == 15 || (op == OP_REPEAT && dst > 1) || header == 207)
        return SUCCESS_MARKER;
    uint32_t position = (uint32_t)(r->pos - 1);
    if (layout) {
        if (position == layout->offset)
            layout->result = layout->next;
        if (op != OP_REPEAT)
            ++layout->next;
    }
    if (!scan) {
        if (!debit(m, 1))
            return INVALID;
        ++m->result.dispatches;
    }
    if (op == OP_REPEAT) {
        uint8_t last_ordinal, short_length;
        uint32_t length;
        if (s->loops >= MAX_REPEAT || !rs_byte(r, &last_ordinal))
            return INVALID;
        if (dst) {
            if (!rs_read_widerepeat(r, &length))
                return INVALID;
        } else {
            if (!rs_byte(r, &short_length) || short_length > r->bytes.len - r->pos)
                return INVALID;
            length = short_length;
        }
        if (!scan && !charge_repeat(m, length))
            return INVALID;
        enter_repeat(m, r, &s->frames[s->depth], &s->ordinals[s->loops], last_ordinal, length, scan);
        if (layout) {
            layout->repeat_start[s->loops] = layout->next;
            layout->last_ordinal[s->loops] = last_ordinal;
        }
        ++s->depth;
        ++s->loops;
    } else if (op == OP_POLICY) {
        uint8_t kind;
        if (!rs_byte(r, &kind))
            return INVALID;
        if (dst && requires_zero_destination(kind))
            return SUCCESS_MARKER;
        if (kind == P_IF) {
            uint8_t selector;
            uint64_t yes_size, no_size;
            if (s->depth - s->loops >= MAX_IF || !rs_byte(r, &selector) || !rs_compact(r, &yes_size) || !rs_compact(r, &no_size))
                return INVALID;
            if (!enter_branch(m, r, &s->frames[s->depth], selector, yes_size, no_size, scan))
                return INVALID;
            ++s->depth;
        } else if (scan) {
            Outcome status = scan_policy(r, kind);
            if (status != COMPLETE)
                return status;
        } else if (kind == P_SIGSITE) {
            if (!signature_site(m, r, program, position, s->ordinals))
                return INVALID;
        } else if (!rs_policy_op(m, r, kind, dst))
            return INVALID;
    } else if (scan) {
        if (scan_base(r, op) != COMPLETE)
            return INVALID;
    } else if (!rs_base_op(m, r, op, dst))
        return INVALID;
    return COMPLETE;
}"# := rfl

/-- What the declarative scanner needs to update its cursor and range
stack. The branch and repeat ranges are checked before pushing a frame. -/
inductive ScannerHeader where
  | plain
  | marker
  | branch (selector : UInt8) (yes no : Nat)
  | loop (last : UInt8) (length : Nat)
  deriving Repr

def byteRead : ScanRead UInt8 :=
  .take 1 fun
    | [b] => pure b
    | _ => .reject

def compactRead : ScanRead Nat := do
  let marker ← byteRead
  if marker < 253 then return marker.toNat
  let payload ← .take (Wire.CPolicyFrame.fieldWidth marker).toNat pure
  match VM.readCompact (marker :: payload) with
  | some (n, []) => pure n
  | _ => .reject

def ifOperands (output : UInt8 → Nat → Nat → α) : ScanRead α := do
  let selector ← byteRead
  let yes ← compactRead
  let no ← compactRead
  return output selector yes no

private def baseRead (family : Nat) : ScanRead ScannerHeader :=
  match BaseScan.selected family with
  | .fixed n => if n = 0 then .reject else .skip n (pure .plain)
  | .special (.vector leading) => .skip leading (do
    let count ← byteRead
    .skip count.toNat (pure .plain))
  | .special (.equal tag) => do
    let selector ← byteRead
    if selector != tag then return .plain
    let length ← byteRead
    .skip length.toNat (pure .plain)

private def policyRead (dst depth : Nat) : ScanRead ScannerHeader := do
  let kind ← byteRead
  if dst != 0 && requiresZero kind then return .marker
  if kind.toNat = ifKind then
    if 32 ≤ depth then .reject else ifOperands ScannerHeader.branch
  else
    match (scanPolicyFormat kind).toNat with
    | 4 => do
      let length ← compactRead
      .skip length (pure .plain)
    | 6 => do
      let width ← byteRead
      if width != 0 then .skip (6 * width.toNat) (pure .plain)
      else
        let id ← compactRead
        return if id ≤ 1 then .plain else .marker
    | 7 => do
      let selector ← byteRead
      if selector = 0xfe then .skip 1 (pure .plain) else pure .plain
    | 8 => pure .marker
    | count => .skip count (pure .plain)

private def repeatRead (dst depth : Nat) : ScanRead ScannerHeader := do
  if 4 ≤ depth then .reject else
    let last ← byteRead
    if dst = 0 then return .loop last (← byteRead).toNat
    else
      let field ← .take 3 pure
      match field with
      | [lo, mid, hi] =>
        let length := WideRepeat.wireLength lo mid hi
        if 256 ≤ length then pure (.loop last length) else .reject
      | _ => .reject

private def afterHeader (ifs loops : Nat) (header : UInt8) : ScanRead ScannerHeader :=
  let (family, dst) := ScanHeader.baseArgs header
  if family = 2 ∨ family = 8 ∨ family = 15 ∨
      (family = 5 ∧ 1 < dst) ∨ header = 0xcf then pure .marker
  else if family = 5 then repeatRead dst loops
  else if family = 11 then policyRead dst ifs
  else baseRead family

/-- The operand-read control flow of the patched walk_header in scan
mode. The actual header load is separate from its operands, and wide
lengths are one three-byte read. No opcode work debit runs in this mode. -/
def scanHeaderRead (ifs loops : Nat) : ScanRead ScannerHeader :=
  byteRead.bind (afterHeader ifs loops)

theorem scanHeader_progress (program : Bytes) (width limit ifs loops : Nat)
    (pos : ScanPosition) (inside : pos.pos ≤ limit) (frontier : pos.visited ≤ frameCount pos.pos width)
    (out : ScanRead.Result ScannerHeader)
    (ran : (scanHeaderRead ifs loops).flat program width limit pos = some out) :
    pos.pos < out.2.pos := by
  simp only [scanHeaderRead, byteRead, ScanRead.bind, ScanRead.flat] at ran
  split at ran
  · rename_i h
    let next : ScanPosition := ⟨pos.pos + 1, sweptCursor width pos.pos 1 pos.visited⟩
    have fits : next.pos ≤ limit := by change pos.pos + 1 ≤ limit; have := h.1; omega
    have within := (sweptCursor_bounds width pos.pos 1 pos.visited frontier).2
    cases head : (program.drop pos.pos).take 1 with
    | nil => simp [head, ScanRead.bind, ScanRead.flat] at ran
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [head] at ran
        have moved := (ScanRead.flat_bounds program width limit
          (afterHeader ifs loops b) next fits within out ran).1
        change pos.pos + 1 ≤ out.2.pos at moved
        omega
      | cons c tail => simp [head, ScanRead.bind, ScanRead.flat] at ran
  · contradiction

def ScannerHeader.permitted (ifs loops : Nat) : ScannerHeader → Prop
  | .branch .. => ifs < 32
  | .loop .. => loops < 4
  | _ => True

private theorem base_permitted (family ifs loops : Nat) :
    (baseRead family).All (ScannerHeader.permitted ifs loops) := by
  unfold baseRead
  split
  · split <;> trivial
  · change (byteRead.bind _).All _
    exact ScanRead.all_bind _ _ _ (fun _ => trivial)
  · apply ScanRead.all_bind
    intro selector
    split
    · trivial
    · exact ScanRead.all_bind _ _ _ (fun _ => trivial)

private theorem policy_permitted (dst ifs loops : Nat) :
    (policyRead dst ifs).All (ScannerHeader.permitted ifs loops) := by
  unfold policyRead
  apply ScanRead.all_bind
  intro kind
  split
  · trivial
  split
  · split
    · trivial
    · rename_i allowed
      unfold ifOperands
      apply ScanRead.all_bind
      intro selector
      apply ScanRead.all_bind
      intro yes
      apply ScanRead.all_bind
      intro no
      exact Nat.lt_of_not_ge allowed
  · split
    · exact ScanRead.all_bind _ _ _ (fun _ => trivial)
    · apply ScanRead.all_bind
      intro width
      split
      · trivial
      · apply ScanRead.all_bind
        intro id
        split <;> trivial
    · apply ScanRead.all_bind
      intro selector
      split <;> trivial
    · trivial
    · trivial

private theorem repeat_permitted (dst ifs loops : Nat) :
    (repeatRead dst loops).All (ScannerHeader.permitted ifs loops) := by
  unfold repeatRead
  split
  · trivial
  · rename_i allowed
    apply ScanRead.all_bind
    intro last
    split
    · exact ScanRead.all_bind _ _ _ (fun _ => Nat.lt_of_not_ge allowed)
    · intro bytes
      simp only [pure, ScanRead.bind]
      split
      · split
        · exact Nat.lt_of_not_ge allowed
        · trivial
      · trivial

/-- The C depth guards are applied before opening either kind of frame.
This result allows the scan driver to use its fixed frame array. -/
theorem scanHeader_permitted (program : Bytes) (width limit ifs loops : Nat)
    (pos : ScanPosition) (out : ScanRead.Result ScannerHeader)
    (ran : (scanHeaderRead ifs loops).flat program width limit pos = some out) :
    out.1.permitted ifs loops := by
  apply ScanRead.flat_all _ ran
  unfold scanHeaderRead
  apply ScanRead.all_bind
  intro header
  unfold afterHeader
  dsimp
  split
  · trivial
  · split
    · exact repeat_permitted _ _ _
    · split
      · exact policy_permitted _ _ _
      · exact base_permitted _ _ _

private theorem byte_bounded : byteRead.Bounded 8 := by
  refine ⟨by decide, ?_⟩
  intro bytes
  cases bytes with
  | nil => trivial
  | cons _ rest => cases rest <;> trivial

private theorem compact_bounded : compactRead.Bounded 8 := by
  unfold compactRead
  apply ScanRead.bounded_bind _ _ _ byte_bounded
  intro marker
  split
  · trivial
  · refine ⟨?_, ?_⟩
    · unfold Wire.CPolicyFrame.fieldWidth
      repeat' first | split
      all_goals decide
    · intro bytes
      simp only [pure, ScanRead.bind]
      split <;> trivial

private theorem base_bounded (family : Nat) : (baseRead family).Bounded 8 := by
  unfold baseRead
  split
  · split <;> trivial
  · change (byteRead.bind _).Bounded _
    exact ScanRead.bounded_bind _ _ _ byte_bounded (fun _ => trivial)
  · apply ScanRead.bounded_bind _ _ _ byte_bounded
    intro selector
    split
    · trivial
    · exact ScanRead.bounded_bind _ _ _ byte_bounded (fun _ => trivial)

private theorem policy_bounded (dst depth : Nat) : (policyRead dst depth).Bounded 8 := by
  unfold policyRead
  apply ScanRead.bounded_bind _ _ _ byte_bounded
  intro kind
  split
  · trivial
  split
  · split
    · trivial
    · unfold ifOperands
      apply ScanRead.bounded_bind _ _ _ byte_bounded
      intro selector
      apply ScanRead.bounded_bind _ _ _ compact_bounded
      intro yes
      exact ScanRead.bounded_bind _ _ _ compact_bounded (fun _ => trivial)
  · split
    · exact ScanRead.bounded_bind _ _ _ compact_bounded (fun _ => trivial)
    · apply ScanRead.bounded_bind _ _ _ byte_bounded
      intro width
      split
      · trivial
      · exact ScanRead.bounded_bind _ _ _ compact_bounded (fun _ => trivial)
    · apply ScanRead.bounded_bind _ _ _ byte_bounded
      intro selector
      split <;> trivial
    · trivial
    · trivial

private theorem repeat_bounded (dst loops : Nat) : (repeatRead dst loops).Bounded 8 := by
  unfold repeatRead
  split
  · trivial
  · apply ScanRead.bounded_bind _ _ _ byte_bounded
    intro last
    split
    · exact ScanRead.bounded_bind _ _ _ byte_bounded (fun _ => trivial)
    · refine ⟨by decide, ?_⟩
      intro bytes
      simp only [pure, ScanRead.bind]
      split
      · split <;> trivial
      · trivial

/-- Every materialized read of the patched scanner is at most eight
bytes. Its 520-byte spanning guard cannot reject an otherwise legal
scan or signature-site operand. -/
theorem scanHeader_bounded (ifs loops : Nat) : (scanHeaderRead ifs loops).Bounded 8 := by
  unfold scanHeaderRead
  apply ScanRead.bounded_bind _ _ _ byte_bounded
  intro header
  unfold afterHeader
  dsimp
  split
  · trivial
  · split
    · exact repeat_bounded _ _
    · split
      · exact policy_bounded _ _
      · exact base_bounded _

end RegScript.CSource.Lookback
