import RegScript.CSourceFrontend

namespace RegScript.CSource.ReleaseRoute

/-- The effects selected by the production rs_policy_op switch after the
header has handled IF, SIGSITE and upgrade markers. -/
inductive Arm where
  | literal | boundary | arithmetic | byteop | hash | equal | binaryTruth | unaryTruth
  | size | move | depth | stackAt | toAlt | fromAlt | timelock | reserved
  | loadCurve | schnorr | reject
  deriving DecidableEq, Repr

private def Arm.lines (sizeMax : String) : Arm → List String
  | .literal => [
    "        {",
    "            Reader *input = kind == P_CONST ? r : &m->stream;",
    "            return rs_compact(input, &n) && n <= 520 && debit(m, units((size_t)n, 8)) && rs_take(input, (size_t)n, &a) && rs_write_value(m, dst, a);",
    "        }"]
  | .boundary => ["        return word_boundary(m, r, kind, dst);"]
  | .arithmetic => [
    "        return arithmetic(m, r, kind, dst);"]
  | .byteop => [
    "        return byteop(m, r, kind, dst);"]
  | .hash => [
    "        return rs_operand(m, r, &a) && rs_policy_hash(m, kind, a, dst);"]
  | .equal => [
    "        if (!rs_operand(m, r, &a) || !rs_operand(m, r, &b))",
    "            return 0;",
    "        if (!debit(m, units(a.len > b.len ? a.len : b.len, 8)))",
    "            return 0;",
    "        return put_bool(m, dst, a.len == b.len && (!a.len || !memcmp(a.data, b.data, a.len)));"]
  | .binaryTruth => [
    "        if (!rs_operand(m, r, &a) || !rs_operand(m, r, &b) || !debit(m, units(a.len + b.len, 8)))",
    "            return 0;",
    "        value = kind == P_BOOLAND ? truth(a) && truth(b) : truth(a) || truth(b);",
    "        return put_bool(m, dst, value);"]
  | .unaryTruth => [
    "        if (!rs_operand(m, r, &a) || !debit(m, units(a.len, 8)))",
    "            return 0;",
    "        value = truth(a);",
    "        if (kind == P_VERIFY)",
    "            return value;",
    "        return put_bool(m, dst, kind == P_NOT ? !value : value);"]
  | .size => [
    "        return rs_operand(m, r, &a) && write_word(m, dst, a.len);"]
  | .move => [
    "        return rs_operand(m, r, &a) && debit(m, units(a.len, 8)) && rs_write_value(m, dst, a);"]
  | .depth => [
    "        if (m->deques)",
    "            return m->deques->count && write_word(m, dst, m->deques->banks[0].count);",
    "        return write_word(m, dst, m->main_count);"]
  | .stackAt => [
    "        if (!numeric_operand(m, r, &n) || n > " ++ sizeMax ++ ")",
    "            return 0;",
    "        return rs_stack_at(m, (size_t)n, kind == P_TAKE, &b) && rs_write_value(m, dst, b);"]
  | .toAlt => [
    "        return rs_operand(m, r, &a) && debit(m, units(a.len, 8)) && rs_alt_push(m, a);"]
  | .fromAlt => [
    "        return rs_alt_pop(m, &a) && debit(m, units(a.len, 8)) && rs_write_value(m, dst, a);"]
  | .timelock => [
    "        return rs_operand(m, r, &a) && timelock(m->v, kind, a);"]
  | .reserved => [
    "        return rs_take(r, 1, &a);"]
  | .loadCurve => [
    "        return load_curve(m, r);"]
  | .schnorr => [
    "        return schnorr(m, r, dst);"]
  | .reject => ["        return 0;"]

private structure Switch where
  cases : List (List (String × Nat) × Arm)
  fallback : Arm

private def Switch.lines (s : Switch) (sizeMax : String) : List String := [
    "_Bool rs_policy_op(Machine *m, Reader *r, unsigned int kind, unsigned int dst) {",
    "    RsSpan a, b;",
    "    uint64_t n;",
    "    _Bool value;",
    "    switch (kind) {"] ++
  s.cases.flatMap (fun (labels, arm) => labels.map (fun (name, _) => "      case " ++ name ++ ":") ++
    arm.lines sizeMax) ++ ["      default:"] ++ s.fallback.lines sizeMax ++ ["    }", "}"]

local macro "label!" s:str : term => `(($s, cEnumValue! $s))

private def imported : {s : Switch // ["18446744073709551615UL", "18446744073709551615ULL", "4294967295U"].any
    (fun sizeMax => [sizeMax, "(" ++ sizeMax ++ ")"].any
      (fun literal => cHandlerLines! "policy.c" "rs_policy_op" == s.lines literal))} :=
  ⟨⟨[
    ([label! "P_CONST", label! "P_ARG"], .literal),
    ([label! "P_LOAD32", label! "P_LOADCOMPACT", label! "P_PACKCOMPACT", label! "P_PACK", label! "P_UNPACK"], .boundary),
    ([label! "P_ADD", label! "P_SUB", label! "P_NUMEQUAL", label! "P_LT", label! "P_MUL"], .arithmetic),
    ([label! "P_XOR", label! "P_AND", label! "P_OR", label! "P_INVERT", label! "P_BYTEREV"], .byteop),
    ([label! "P_RIPEMD160", label! "P_SHA1", label! "P_HASH256", label! "P_HASH160"], .hash),
    ([label! "P_EQUAL"], .equal),
    ([label! "P_BOOLAND", label! "P_BOOLOR"], .binaryTruth),
    ([label! "P_TRUTH", label! "P_NOT", label! "P_VERIFY"], .unaryTruth),
    ([label! "P_SIZE"], .size),
    ([label! "P_MOVE"], .move),
    ([label! "P_DEPTH"], .depth),
    ([label! "P_PEEK", label! "P_TAKE"], .stackAt),
    ([label! "P_TOALT"], .toAlt),
    ([label! "P_FROMALT"], .fromAlt),
    ([label! "P_ABS_HEIGHT", label! "P_ABS_TIME", label! "P_REL_BLOCKS", label! "P_REL_TIME512"], .timelock),
    ([label! "P_RES1", label! "P_RES2"], .reserved),
    ([label! "P_LOADCURVE"], .loadCurve),
    ([label! "P_BIP340SCHNORR"], .schnorr)], .reject⟩, by decide +kernel⟩

def route (kind : UInt8) : Arm :=
  let selected := imported.val.cases.find? fun (labels, _) => labels.any (fun (_, n) => kind.toNat == n)
  (selected.map Prod.snd).getD imported.val.fallback

def wireArm (kind : UInt8) : Arm := match kind.toNat with
  | 0x00 | 0x01 => .literal
  | 0x2a | 0x2b | 0x2c | 0x2d | 0x2e => .boundary
  | 0x04 | 0x05 | 0x06 | 0x07 | 0x20 => .arithmetic
  | 0x25 | 0x26 | 0x27 | 0x28 | 0x29 => .byteop
  | 0x0c | 0x0d | 0x0e | 0x0f => .hash
  | 0x02 => .equal
  | 0x08 | 0x09 => .binaryTruth
  | 0x03 | 0x0a | 0x13 => .unaryTruth
  | 0x0b => .size
  | 0x15 => .move
  | 0x16 => .depth
  | 0x17 | 0x18 => .stackAt
  | 0x19 => .toAlt
  | 0x1a => .fromAlt
  | 0x11 | 0x1c | 0x12 | 0x1d => .timelock
  | 0x1e | 0x1f => .reserved
  | 0x23 => .loadCurve
  | 0x24 => .schnorr
  | _ => .reject

theorem route_eq (kind : UInt8) : route kind = wireArm kind := by
  have all : ∀ i : Fin 256, route i.val.toUInt8 = wireArm i.val.toUInt8 := by decide +kernel
  simpa using all ⟨kind.toNat, kind.toNat_lt⟩

end RegScript.CSource.ReleaseRoute
