import RegScript.CSourceFrontend

namespace RegScript.CSource.BaseExec

inductive Helper where
  | hash (family : Nat)
  | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash
  deriving DecidableEq

private inductive Arm where
  | read | hash | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash | reject

private def Arm.render : Arm → String
  | .read => "rs_byte(r, &n) && n && rs_take(&m->stream, n, &data) && rs_write_value(m, dst, data)"
  | .hash => "rs_hash_op(m, r, op, dst)"
  | .slice => "slice(m, r, dst)"
  | .joinBits => "join_bits(m, r, dst)"
  | .join => "join(m, r, dst)"
  | .digits => "digits(m, r, dst)"
  | .sumAbs => "sum_abs(m, r, dst)"
  | .verifyEqual => "verify_equal(m, r, dst)"
  | .sighash => "sighash(m, r, dst)"
  | .reject => "0"

private abbrev Label := String × Nat
private structure Switch where
  cases : List (List Label × Arm)
  fallback : Arm

private def Switch.lines (s : Switch) : List String := [
  "_Bool rs_base_op(Machine *m, Reader *r, unsigned int op, unsigned int dst) {",
  "    RsSpan data;", "    uint8_t n;", "    switch (op) {"] ++
  s.cases.flatMap (fun (labels, arm) => labels.map (fun (name, _) => "      case " ++ name ++ ":") ++
    ["        return " ++ arm.render ++ ";"]) ++
  ["      default:", "        return " ++ s.fallback.render ++ ";", "    }", "}"]

local macro "label!" l:str : term => `(($l, cEnumValue! $l))

private def imported : { s : Switch // (cHandlerLines! "values.c" "rs_base_op") = s.lines } :=
  ⟨⟨[([label! "OP_READ"], .read), ([label! "OP_HASH", label! "OP_PATH", label! "OP_CHAIN"], .hash),
     ([label! "OP_SLICE"], .slice), ([label! "OP_JOIN_BITS"], .joinBits), ([label! "OP_JOIN"], .join),
     ([label! "OP_DIGITS"], .digits), ([label! "OP_SUM_ABS"], .sumAbs),
     ([label! "OP_VERIFY_EQUAL"], .verifyEqual), ([label! "OP_SIGHASH"], .sighash)], .reject⟩,
   by decide +kernel⟩

inductive Target where
  | read | helper (h : Helper) | reject
  deriving DecidableEq

def route (family : Nat) : Target :=
  let selected := imported.val.cases.find? fun (labels, _) => labels.any (fun (_, n) => family == n)
  match (selected.map Prod.snd).getD imported.val.fallback with
  | .read => .read
  | .reject => .reject
  | .hash => .helper (.hash family)
  | .slice => .helper .slice
  | .joinBits => .helper .joinBits
  | .join => .helper .join
  | .digits => .helper .digits
  | .sumAbs => .helper .sumAbs
  | .verifyEqual => .helper .verifyEqual
  | .sighash => .helper .sighash

def wire (family : Fin 16) : Target :=
    match family.val with
    | 0 => .read
    | 1 | 7 | 14 => .helper (.hash family.val)
    | 3 => .helper .slice
    | 4 => .helper .joinBits
    | 6 => .helper .join
    | 9 => .helper .digits
    | 10 => .helper .sumAbs
    | 12 => .helper .verifyEqual
    | 13 => .helper .sighash
    | _ => .reject

/-- The complete production switch, including shared HASH/PATH/CHAIN
labels and the default return, for every family decoded from a header. -/
theorem route_eq (family : Fin 16) : route family.val =
    wire family := by
  revert family
  decide +kernel

end RegScript.CSource.BaseExec

namespace RegScript.CSource.HashExec

inductive Handler where | vector | path | chain
  deriving DecidableEq

private def handlerName : Handler → String
  | .vector => "hash_vector" | .path => "path" | .chain => "chain"

private def switchLines (t : List (String × Nat × Handler)) := [
  "_Bool rs_hash_op(Machine *m, Reader *r, unsigned int op, unsigned int dst) {",
  "    switch (op) {"] ++ t.flatMap (fun (name,_,h) => ["      case " ++ name ++ ":",
    "        return " ++ handlerName h ++ "(m, r, dst);"]) ++ ["      default:", "        return 0;", "    }", "}"]

private def dispatch : {t : List (String × Nat × Handler) // (cHandlerLines! "hash.c" "rs_hash_op") = switchLines t} :=
  ⟨[("OP_HASH", cEnumValue! "OP_HASH", .vector), ("OP_PATH", cEnumValue! "OP_PATH", .path),
    ("OP_CHAIN", cEnumValue! "OP_CHAIN", .chain)], by decide +kernel⟩

def route (op : Nat) := (dispatch.val.find? fun entry => entry.2.1 == op).map fun entry => entry.2.2

def wire (op : Fin 16) : Option Handler := match op.val with
    | 1 => some .vector | 7 => some .path | 14 => some .chain | _ => none

theorem route_eq (op : Fin 16) : route op = wire op := by
  revert op; decide +kernel

end RegScript.CSource.HashExec
