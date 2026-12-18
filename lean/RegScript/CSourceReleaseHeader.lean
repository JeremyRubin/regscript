import RegScript.WalkSource
import RegScript.CSourceBankScan
import RegScript.CSourceScanBase
import RegScript.CSourceScanControl
import RegScript.CSourceReleaseBatch
import RegScript.ReleaseScan

namespace RegScript.CSource.ReleaseHeader
open Wire

private structure Dispatch where
  shift : Nat
  mask : Nat
  marker1 : Nat
  marker2 : Nat
  marker3 : Nat
  equalMarker : Nat
  cost : Nat
  firstBank : Nat
  lastBank : Nat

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
  "        if (m->deques) {",
  "            if (is_deque_policy_marker(kind))",
  "                return SUCCESS_MARKER;",
  "            if (kind == RS_DEQUE_BATCH)",
  "                return !dst && !s->definition && s->loops < MAX_REPEAT && deque_batch(m, s, scan) ? COMPLETE : INVALID;",
  "            if (kind == RS_DEQUE_CALL) {",
  "                uint32_t id;",
  "                if (dst || s->definition || !rs_uleb32(r, &id) || id >= m->deques->routine_count)",
  "                    return INVALID;",
  "                return scan || call_deque_routine(m, &m->deques->routines[id], s->depth, s->loops) ? COMPLETE : INVALID;",
  "            }",
  s!"            if (kind >= {d.firstBank} && kind <= {d.lastBank}) \{",
  "                if (dst == RS_REGISTERS)",
  "                    return INVALID;",
  "                return (scan ? scan_deque_op(r, kind) : rs_deque_op(m, r, kind, dst)) ? COMPLETE : INVALID;",
  "            }",
  "            if (s->definition && kind == P_SIGSITE)",
  "                return INVALID;",
  "        }",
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

open RestrictedC.Verifier

/-- Read the dispatch constants from walk_header. Its full declaration
check below separately covers the unprojected layout and stack updates. -/
private def projectDispatch (body : Stmt) : Option Dispatch := do
  let .block [_, _, .declare [op,dest], early, _, _, paid, dispatch, _] := body | none
  let some (.convert .integral _ (.op ">>" _ _ (.num shift _))) := op.init | none
  let some (.convert .integral _ (.op "&" _ _ (.num mask _))) := dest.init | none
  let .branch (.op "||" _ (.op "||" _ tests (.group repeatTest)) (.op "==" _ _ (.hex equalMarker _)))
      (.ret (.convert .integral _ (.enumVal "SUCCESS_MARKER"))) .absent := early | none
  let .op "&&" _ (.op "==" _ _ (.convert .integral _ (.enumVal "OP_REPEAT")))
      (.load (.var "dst" _)) := repeatTest | none
  let .op "||" _ (.op "||" _ a bTest) c := tests | none
  let marker := fun e => match e with
    | Expr.op "==" _ (.load (.var "op" _)) (.convert .integral _ (.num n _)) => some n
    | _ => none
  let .branch _ (.block [.branch (.unary "!" _ (.call _ (.convert .function _ (.fn "debit" _))
      [_,.convert .integral _ (.num cost _)])) _ _, _]) .absent := paid | none
  let .branch _ _ (.branch (.op "==" _ _ (.convert .integral _ (.enumVal "OP_POLICY")))
      (.block [_,_,deques,zero,branchStmt]) _) := dispatch | none
  let .branch _ (.block [policyMarker,_,_,banks,_]) .absent := deques | none
  let .branch (.call _ (.convert .function _ (.fn "is_deque_policy_marker" _)) _)
      (.ret (.convert .integral _ (.enumVal "SUCCESS_MARKER"))) .absent := policyMarker | none
  let .branch (.op "&&" _ (.op ">=" _ _ (.hex firstBank _)) (.op "<=" _ _ (.hex lastBank _)))
      _ .absent := banks | none
  let .branch (.op "&&" _ (.load (.var "dst" _)) (.convert .integral _
      (.call _ (.convert .function _ (.fn "requires_zero_destination" _)) _)))
      (.ret (.convert .integral _ (.enumVal "SUCCESS_MARKER"))) .absent := zero | none
  let .branch (.op "==" _ _ (.enumVal "P_IF")) _ _ := branchStmt | none
  return ⟨shift,mask,← marker a,← marker bTest,← marker c,equalMarker,cost,firstBank,lastBank⟩

private def dispatch := (projectDispatch Walk.walkHeader.body).get (by rfl)

private theorem header_source : cFunctionLines! "walk_header" = dispatch.lines := by decide +kernel

private inductive Route where
  | marker | loop | policy | base

private def dst (h : UInt8) := h.toNat &&& dispatch.mask

/-- The unsigned family and destination passed to rs_base_op. -/
def baseArgs (h : UInt8) : Nat × Nat := (h.toNat >>> dispatch.shift, dst h)

theorem baseArgs_eq (h : UInt8) : baseArgs h = (h.toNat / 16, h.toNat % 16) := by
  have table : ∀ i : Fin 256, baseArgs i.val.toUInt8 = (i.val / 16, i.val % 16) := by
    decide +kernel
  simpa using table ⟨h.toNat, h.toNat_lt⟩

private def route (h : UInt8) : Route :=
  let op := h.toNat >>> dispatch.shift
  let rep := cEnumValue! "OP_REPEAT"
  if op == dispatch.marker1 || op == dispatch.marker2 ||
      op == dispatch.marker3 || (op == rep && dst h != 0) ||
      h.toNat == dispatch.equalMarker then .marker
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

def dispatchCost : Nat := dispatch.cost

private def markerExpr (kind : Nat) : Expr → Option Bool
  | .group x => markerExpr kind x
  | .op "||" _ x y => do return (← markerExpr kind x) || (← markerExpr kind y)
  | .op "&&" _ x y => do return (← markerExpr kind x) && (← markerExpr kind y)
  | .op op _ (.load (.param "kind" _)) (.convert .integral _ (.enumVal name)) =>
    match op, name with
    | "==", "P_RIPEMD160" => some (kind == cEnumValue! "P_RIPEMD160")
    | "==", "P_SHA1" => some (kind == cEnumValue! "P_SHA1")
    | "==", "P_HASH160" => some (kind == cEnumValue! "P_HASH160")
    | ">=", "P_DEPTH" => some (cEnumValue! "P_DEPTH" ≤ kind)
    | "<=", "P_FROMALT" => some (kind ≤ cEnumValue! "P_FROMALT")
    | _, _ => none
  | _ => none

private def markerTest (kind : Nat) : Option Bool :=
  match Walk.isDequePolicyMarker.body with
  | .block [.ret (.convert .truth _ test)] => markerExpr kind test
  | _ => none

private def markerKind (k : UInt8) := (markerTest k.toNat).get (by rfl)

private def afterPolicy (header k : UInt8) (memory : Bytes) (r : Reader) : Option Wire.Frame := do
  if dst header != 0 && ReleaseFrame.requiresZero k then return .success
  if k.toNat = ReleaseFrame.ifKind then ScanControl.branchFrame memory r
  else (PolicyRead.scan k memory r).map (PolicyRead.observed k memory r)

private theorem afterPolicy_eq (h k : UInt8) {memory : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (narrow : sizeMax < 2^32)
    (destination : (dst h != 0) = (h != 0xb0)) :
    afterPolicy h k memory r = ReleaseControl.policy h k (r.unread memory) := by
  rw [← ReleaseFrame.native_policy_eq]
  unfold afterPolicy ReleaseFrame.nativePolicy
  rw [destination]
  by_cases reserved : h != 0xb0 && ReleaseFrame.requiresZero k
  · simp [reserved]
  · simp [reserved, ReleaseFrame.shape]
    by_cases isIf : k.toNat = ReleaseFrame.ifKind
    · rw [if_pos isIf, if_pos isIf, ScanControl.branch_eq live narrow]
      have lit : k = 0x14 := UInt8.toNat_inj.mp isIf
      rw [lit]
      rfl
    · rw [if_neg isIf, if_neg isIf, PolicyRead.ordinary_policy live]

private inductive Special where
  | policyMarker | batch | call | bank | forbiddenSite | ordinary

private def special (definition : Bool) (k : UInt8) : Special :=
  if markerKind k then .policyMarker
  else if k.toNat = cEnumValue! "RS_DEQUE_BATCH" then .batch
  else if k.toNat = cEnumValue! "RS_DEQUE_CALL" then .call
  else if dispatch.firstBank ≤ k.toNat && k.toNat ≤ dispatch.lastBank then .bank
  else if definition && k.toNat = cEnumValue! "P_SIGSITE" then .forbiddenSite
  else .ordinary

private def specialSpec (definition : Bool) (k : UInt8) : Special :=
  if ReleaseControl.policyMarker k.toNat then .policyMarker
  else if k.toNat = 0x3e then .batch
  else if k.toNat = 0x3f then .call
  else if 0x40 ≤ k.toNat && k.toNat ≤ 0xa6 then .bank
  else if definition && k.toNat = 0x1b then .forbiddenSite
  else .ordinary

private theorem special_eq (definition : Bool) (k : UInt8) :
    special definition k = specialSpec definition k := by rfl

private def policyFrame (d : ReleaseDirectory.Directory) (definition : Bool) (loops : Nat)
    (h k : UInt8) (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame := do
  let bytes := r.unread mem
  match special definition k with
  | .policyMarker => some (.ordinary .success)
  | .forbiddenSite => none
  | .batch =>
    guard (dst h = 0 ∧ !definition ∧ loops < RoutineDepth.repeatLimit)
    let (batch, rest) ← ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) bytes
    return .special (.batch batch) rest
  | .call =>
    guard (dst h = 0 ∧ !definition)
    let (id, rest) ← BankScan.distance bytes
    guard (id < d.routines.length)
    return .special (.call id) rest
  | .bank => BankScan.operands (dst h) k.toNat bytes
  | .ordinary => return .ordinary (← afterPolicy h k mem r)

def operands (d : ReleaseDirectory.Directory) (definition : Bool) (loops : Nat)
    (h : UInt8) (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame :=
  match route h with
  | .marker => some (.ordinary .success)
  | .loop => (ScanControl.repeatFrame mem r).map .ordinary
  | .base => (BaseScan.scanBaseFrame h mem r).map .ordinary
  | .policy => do
    let (k, args) ← Reader.byte? mem r
    policyFrame d definition loops h k mem args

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

/-- The source header's base and ordinary policy reads use bounded physical
cursors. Declared operands consume the cursor's immutable unread suffix. -/
theorem operands_eq (d : ReleaseDirectory.Directory) (definition : Bool) (loops : Nat)
    {r : Reader} {mem : Bytes} {max : Nat} (live : r.Live mem max) (narrow : max < 2^32)
    (h : UInt8) : operands d definition loops h mem r =
      ReleaseControl.frame d definition loops h (r.unread mem) := by
  have spec := families h
  unfold operands
  cases sel : route h <;> rw [sel] at spec
  case marker =>
    obtain hs | ⟨f, ne⟩ | eq := spec
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with f | f | f <;> simp [ReleaseControl.frame, f, Wire.frame]
    · simp [ReleaseControl.frame, f, ne, Wire.frame]
    · subst h; rfl
  case loop =>
    change h = 0x50 at spec
    subst h
    rw [ScanControl.repeat_eq live]
    change (Wire.frame 0x50 (r.unread mem)).map _ = (Wire.frame 0x50 (r.unread mem)).bind _
    cases Wire.frame 0x50 (r.unread mem) <;> rfl
  case base =>
    obtain ⟨ordinary, op⟩ := spec
    simp only [List.mem_cons, List.not_mem_nil, or_false] at op
    rcases op with f|f|f|f|f|f|f|f|f|f|f
    all_goals
      first
      | rw [BaseScan.scanBase_frame live .read _ f ordinary]
      | rw [BaseScan.scanBase_frame live .hash _ f ordinary]
      | rw [BaseScan.scanBase_frame live .slice _ f ordinary]
      | rw [BaseScan.scanBase_frame live .joinBits _ f ordinary]
      | rw [BaseScan.scanBase_frame live .join _ f ordinary]
      | rw [BaseScan.scanBase_frame live .path _ f ordinary]
      | rw [BaseScan.scanBase_frame live .digits _ f ordinary]
      | rw [BaseScan.scanBase_frame live .sumAbs _ f ordinary]
      | rw [BaseScan.scanBase_frame live .equal _ f ordinary]
      | rw [BaseScan.scanBase_frame live .sighash _ f ordinary]
      | rw [BaseScan.scanBase_frame live .chain _ f ordinary]
      simp [ReleaseControl.frame, f, bind, Option.bind]
      cases Wire.frame h (r.unread mem) <;> rfl
  case policy =>
    obtain ⟨pol, dest⟩ := spec
    rw [PolicyRead.byte_step live]
    cases bs : r.unread mem with
    | nil => simp [ReleaseControl.frame, pol]
    | cons k tail =>
      have room : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length live, bs]; simp
      have rest : (r.skip 1).unread mem = tail := by rw [Reader.unread_skip, bs]; rfl
      have backed := Reader.skip_live live room
      have dstEq : dst h = h.toNat % 16 := congrArg Prod.snd (baseArgs_eq h)
      simp only [List.head?_cons, Option.map_some, bind, Option.bind_some, ReleaseControl.frame,
        pol, bne_self_eq_false, Bool.false_eq_true, if_false, policyFrame, special_eq, specialSpec,
        dstEq, afterPolicy_eq h k backed narrow dest, BankScan.operands_eq, BankScan.distance_eq, rest]
      by_cases policyMarker : ReleaseControl.policyMarker k.toNat
      · simp [policyMarker]
      · simp only [policyMarker, Bool.false_eq_true, if_false]
        by_cases batch : k.toNat = 0x3e
        · simp [batch]
        · simp only [batch, if_false]
          by_cases call : k.toNat = 0x3f
          · simp [call]
          · simp only [call, if_false]
            by_cases bank : 0x40 ≤ k.toNat && k.toNat ≤ 0xa6 <;>
              by_cases site : definition && k.toNat = 0x1b <;> simp [bank, site]

end RegScript.CSource.ReleaseHeader
