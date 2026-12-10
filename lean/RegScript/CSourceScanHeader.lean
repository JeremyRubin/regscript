import RegScript.CSourceScanBase
import RegScript.CSourceScanControl

namespace RegScript.CSource.ScanHeader
open Wire

private structure Dispatch where
  shift : Nat
  mask : Nat
  marker1 : Nat
  marker2 : Nat
  marker3 : Nat
  equalMarker : Nat
  cost : Nat

private def Dispatch.lines (d : Dispatch) : List String := [
  "static inline Outcome walk_header(Machine *m, RsSpan program, _Bool scan, Layout *layout, WalkState *s) {",
  "    Reader *r = &s->reader;",
  "    uint8_t header = r->bytes.data[r->pos++];",
  s!"    unsigned int op = header >> {d.shift}, dst = header & {d.mask};",
  s!"    if (op == {d.marker1} || op == {d.marker2} || op == {d.marker3} || (op == OP_REPEAT && dst) || header == {d.equalMarker})",
  "        return SUCCESS_MARKER;",
  "    uint32_t position = (uint32_t)(r->pos - 1);",
  "    if (layout) {",
  "        if (position == layout->offset)",
  "            layout->result = layout->next;",
  "        if (op != OP_REPEAT)",
  "            ++layout->next;",
  "    }",
  "    if (!scan) {",
  s!"        if (!debit(m, {d.cost}))",
  "            return INVALID;",
  "        ++m->result.dispatches;",
  "    }",
  "    if (op == OP_REPEAT) {",
  "        uint8_t last_ordinal, length;",
  "        if (s->loops >= MAX_REPEAT || !rs_byte(r, &last_ordinal) || !rs_byte(r, &length) || length > r->bytes.len - r->pos)",
  "            return INVALID;",
  "        if (!scan && !charge_repeat(m, length))",
  "            return INVALID;",
  "        enter_repeat(m, r, &s->frames[s->depth], &s->ordinals[s->loops], last_ordinal, length, scan);",
  "        if (layout) {",
  "            layout->repeat_start[s->loops] = layout->next;",
  "            layout->last_ordinal[s->loops] = last_ordinal;",
  "        }",
  "        ++s->depth;",
  "        ++s->loops;",
  "    } else if (op == OP_POLICY) {",
  "        uint8_t kind;",
  "        if (!rs_byte(r, &kind))",
  "            return INVALID;",
  "        if (dst && requires_zero_destination(kind))",
  "            return SUCCESS_MARKER;",
  "        if (kind == P_IF) {",
  "            uint8_t selector;",
  "            uint64_t yes_size, no_size;",
  "            if (s->depth - s->loops >= MAX_IF || !rs_byte(r, &selector) || !rs_compact(r, &yes_size) || !rs_compact(r, &no_size))",
  "                return INVALID;",
  "            if (!enter_branch(m, r, &s->frames[s->depth], selector, yes_size, no_size, scan))",
  "                return INVALID;",
  "            ++s->depth;",
  "        } else if (scan) {",
  "            Outcome status = scan_policy(r, kind);",
  "            if (status != COMPLETE)",
  "                return status;",
  "        } else if (kind == P_SIGSITE) {",
  "            if (!signature_site(m, r, program, position, s->ordinals))",
  "                return INVALID;",
  "        } else if (!rs_policy_op(m, r, kind, dst))",
  "            return INVALID;",
  "    } else if (scan) {",
  "        if (scan_base(r, op) != COMPLETE)",
  "            return INVALID;",
  "    } else if (!rs_base_op(m, r, op, dst))",
  "        return INVALID;",
  "    return COMPLETE;",
  "}"]

private def imported : {d : Dispatch // cFunctionLines! "walk_header" = d.lines} :=
  ⟨⟨4, 15, 2, 8, 15, 207, 1⟩, by decide +kernel⟩

private inductive Route where
  | marker | loop | policy | base

private def dst (h : UInt8) := h.toNat &&& imported.val.mask

/-- The unsigned family and destination passed to rs_base_op. -/
def baseArgs (h : UInt8) : Nat × Nat := (h.toNat >>> imported.val.shift, dst h)

theorem baseArgs_eq (h : UInt8) : baseArgs h = (h.toNat / 16, h.toNat % 16) := by
  have table : ∀ i : Fin 256, baseArgs i.val.toUInt8 = (i.val / 16, i.val % 16) := by
    decide +kernel
  simpa using table ⟨h.toNat, h.toNat_lt⟩

private def route (h : UInt8) : Route :=
  let op := h.toNat >>> imported.val.shift
  let rep := cEnumValue! "OP_REPEAT"
  if op == imported.val.marker1 || op == imported.val.marker2 ||
      op == imported.val.marker3 || (op == rep && dst h != 0) ||
      h.toNat == imported.val.equalMarker then .marker
  else if op == rep then .loop
  else if op == cEnumValue! "OP_POLICY" then .policy
  else .base

/-- Base instructions reach rs_base_op in execution mode. -/
def isBase (h : UInt8) : Bool :=
  match route h with | .base => true | _ => false

/-- Return the decoded destination on the production policy arm. -/
def policyDest? (h : UInt8) : Option Nat :=
  match route h with | .policy => some (dst h) | _ => none

theorem policyDest_eq (h : UInt8) (pol : h.toNat / 16 = 11) :
    policyDest? h = some (h.toNat % 16) := by
  have table : ∀ i : Fin 256, i.val.toUInt8.toNat / 16 = 11 →
      policyDest? i.val.toUInt8 = some (i.val.toUInt8.toNat % 16) := by decide +kernel
  simpa using table ⟨h.toNat,h.toNat_lt⟩ (by simpa using pol)

def dispatchCost : Nat := imported.val.cost

/-- Operand-framing projection of a scanning header with no layout request.
The walker checks the nesting budget when entering the resulting frame. -/
def operands (h : UInt8) (mem : Bytes) (r : Reader) : Option Frame :=
  match route h with
  | .marker => some .success
  | .loop => ScanControl.repeatFrame mem r
  | .base => BaseScan.scanBaseFrame h mem r
  | .policy => do
    let (kind, args) ← Reader.byte? mem r
    if dst h != 0 && requiresZero kind then return .success
    if kind.toNat = ifKind then ScanControl.branchFrame mem args
    else (PolicyRead.scan kind mem args).map (PolicyRead.observed kind mem args)

private def family (h : UInt8) : Route → Prop
  | .marker => h.toNat / 16 ∈ [2, 8, 15] ∨ (h.toNat / 16 = 5 ∧ h ≠ 0x50) ∨ h = 0xcf
  | .loop => h = 0x50
  | .policy => h.toNat / 16 = 11 ∧ (dst h != 0) = (h != 0xb0)
  | .base => h ≠ 0xcf ∧
      h.toNat / 16 ∈ [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14]

private instance (h : UInt8) (r : Route) : Decidable (family h r) := by
  cases r <;> unfold family <;> infer_instance

private theorem families (h : UInt8) : family h (route h) := by
  have table : ∀ i : Fin 256, family i.val.toUInt8 (route i.val.toUInt8) := by
    decide +kernel
  simpa using table ⟨h.toNat, h.toNat_lt⟩

theorem operands_eq {r : Reader} {mem : Bytes} {max : Nat}
    (live : r.Live mem max) (narrow : max < 2^32) (header : UInt8) :
    operands header mem r = frame header (r.unread mem) := by
  have spec := families header
  unfold operands
  cases sel : route header <;> rw [sel] at spec
  case marker =>
    obtain hs | ⟨f, ne⟩ | eq := spec
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with f | f | f <;> simp [frame, f]
    · simp [frame, f, ne]
    · subst header; rfl
  case loop =>
    change header = 0x50 at spec
    subst header
    exact ScanControl.repeat_eq live
  case base =>
    obtain ⟨ordinary, op⟩ := spec
    simp only [List.mem_cons, List.not_mem_nil, or_false] at op
    rcases op with f|f|f|f|f|f|f|f|f|f|f
    all_goals first
      | exact BaseScan.scanBase_frame live .read _ f ordinary
      | exact BaseScan.scanBase_frame live .hash _ f ordinary
      | exact BaseScan.scanBase_frame live .slice _ f ordinary
      | exact BaseScan.scanBase_frame live .joinBits _ f ordinary
      | exact BaseScan.scanBase_frame live .join _ f ordinary
      | exact BaseScan.scanBase_frame live .path _ f ordinary
      | exact BaseScan.scanBase_frame live .digits _ f ordinary
      | exact BaseScan.scanBase_frame live .sumAbs _ f ordinary
      | exact BaseScan.scanBase_frame live .equal _ f ordinary
      | exact BaseScan.scanBase_frame live .sighash _ f ordinary
      | exact BaseScan.scanBase_frame live .chain _ f ordinary
  case policy =>
    obtain ⟨pol, destination⟩ := spec
    rw [PolicyRead.byte_step live]
    cases bs : r.unread mem with
    | nil => simp [frame, pol, policyFrame]
    | cons kind tail =>
      have room : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length live, bs]; simp
      have rest : (r.skip 1).unread mem = tail := by rw [Reader.unread_skip, bs]; rfl
      have backed := Reader.skip_live live room
      simp only [List.head?_cons, Option.map_some, bind, Option.bind_some, destination]
      by_cases control : kind.toNat = ifKind
      · have literal : kind = 0x14 := UInt8.toNat_inj.mp control
        rw [if_pos control, ScanControl.branch_eq backed narrow, rest,
          CPolicyFrame.instruction_eq _ _ _ pol, requiresZero_eq, literal]
        rfl
      · rw [if_neg control, PolicyRead.ordinary_policy backed, rest,
          frame_of_scanPolicy _ _ _ control pol]
        rfl

/-- Observe the guarded header load and its complete frame over an immutable
window. An empty window has no header. -/
def decode (mem : Bytes) (r : Reader) : Option Frame := do
  let (h, args) ← Reader.byte? mem r
  operands h mem args

theorem decode_eq {r : Reader} {mem : Bytes} {max : Nat}
    (live : r.Live mem max) (narrow : max < 2^32) :
    decode mem r = (match r.unread mem with | [] => none | h :: tail => frame h tail) := by
  unfold decode
  rw [PolicyRead.byte_step live]
  cases bs : r.unread mem with
  | nil => rfl
  | cons h tail =>
    have room : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length live, bs]; simp
    simp [operands_eq (Reader.skip_live live room) narrow, Reader.unread_skip, bs]

end RegScript.CSource.ScanHeader
