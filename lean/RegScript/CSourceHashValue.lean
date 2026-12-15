import RegScript.CSourceDigest
import RegScript.Policy
namespace RegScript.CSource.PolicyExec.Hash
open VM Digest

private def algName : Algorithm → String
  | .sha256 => "RS_SHA256" | .sha1 => "RS_SHA1" | .ripemd160 => "RS_RIPEMD160"

private structure Branch where
  label : String
  selector : Nat
  assignFirst : Bool
  last : Algorithm

private def SwitchLines (table : List Branch) : List String := [
  "_Bool rs_policy_hash(Machine *m, unsigned int kind, RsSpan value, unsigned int dst) {",
  "    RsHash first = RS_SHA256, last;",
  "    switch (kind) {"] ++ table.flatMap (fun b => [
  "      case " ++ b.label ++ ":",
  "        " ++ (if b.assignFirst then "first = " else "") ++ "last = " ++ algName b.last ++ ";",
  "        break;"]) ++ [
  "      default:",
  "        return 0;",
  "    }",
  "    unsigned int calls = first == RS_SHA256 ? 2 : 1;",
  "    size_t logical_blocks = blocks(value.len) + calls - 1;",
  "    uint8_t out[32], inner[32];",
  "    size_t ripemd_blocks = first == RS_RIPEMD160 ? logical_blocks : last == RS_RIPEMD160;",
  "    if (!debit(m, calls + logical_blocks + units(ripemd_blocks, 4)))",
  "        return 0;",
  "    if (calls == 2) {",
  "        if (!digest(m, first, &value, 1, inner))",
  "            return 0;",
  "        value = (RsSpan){inner, 32};",
  "    }",
  "    if (!digest(m, last, &value, 1, out))",
  "        return 0;",
  "    m->result.hash_calls += calls;",
  "    m->result.hash_blocks += (uint32_t)logical_blocks;",
  "    return rs_write_value(m, dst, (RsSpan){out, last == RS_SHA256 ? 32U : 20U});",
  "}"]

private def imported : {t : List Branch // cHandlerLines! "hash.c" "rs_policy_hash" = SwitchLines t} :=
  ⟨[⟨"P_RIPEMD160", cEnumValue! "P_RIPEMD160", true, .ripemd160⟩,
    ⟨"P_SHA1", cEnumValue! "P_SHA1", true, .sha1⟩,
    ⟨"P_HASH256", cEnumValue! "P_HASH256", false, .sha256⟩,
    ⟨"P_HASH160", cEnumValue! "P_HASH160", false, .ripemd160⟩], by decide +kernel⟩

def plan (op : UInt8) := (imported.val.find? (fun b => b.selector == op.toNat)).map fun b =>
  (if b.assignFirst then b.last else .sha256, b.last)

def compute (ctx : Context) (first last : Algorithm) (double : Bool) (bs : Bytes) := do
  let input ← if double then Digest.call ctx first [bs] else some bs
  Digest.call ctx last [input]

inductive Kind where | ripemd160 | sha1 | hash256 | hash160

def Kind.code : Kind → UInt8
  | .ripemd160 => 0x0c | .sha1 => 0x0d | .hash256 => 0x0e | .hash160 => 0x0f

def Kind.first : Kind → Algorithm
  | .ripemd160 => .ripemd160 | .sha1 => .sha1 | _ => .sha256

def Kind.last : Kind → Algorithm
  | .sha1 => .sha1 | .hash256 => .sha256 | _ => .ripemd160

theorem compute_eq (k : Kind) (ctx : Context) (bs : Bytes) :
    compute ctx k.first k.last (k.first == .sha256) bs = hashValue ctx k.code bs := by
  cases k <;> simp [compute, Kind.code, Kind.first, Kind.last, hashValue, Digest.call_eq,
    Algorithm.width, Algorithm.run]

def hash256 (ctx : Context) (bs : Bytes) : Option Bytes := do
  let (first,last) ← plan 0x0e
  compute ctx first last (first == .sha256) bs

theorem hash256_eq (ctx : Context) (bs : Bytes) : hash256 ctx bs = hashValue ctx 0x0e bs := by
  exact compute_eq .hash256 ctx bs

end RegScript.CSource.PolicyExec.Hash
