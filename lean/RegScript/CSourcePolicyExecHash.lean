import RegScript.CSourceDigest
import RegScript.CSourcePolicyExecCursor

namespace RegScript.CSource.PolicyExec.Hash
open VM MixedExec Digest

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

private def plan (op : UInt8) := (imported.val.find? (fun b => b.selector == op.toNat)).map fun b =>
  (if b.assignFirst then b.last else .sha256, b.last)

private def compute (ctx : Context) (first last : Algorithm) (double : Bool) (bs : Bytes) := do
  let input ← if double then Digest.call ctx first [bs] else some bs
  Digest.call ctx last [input]

def call (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (op : UInt8) :=
  withOperand e.fetch e s ord fun value next => do
    let (first,last) ← plan op
    let calls := if first == .sha256 then 2 else 1
    let logical := Digest.blocks e.abi (borrowLen value) + calls - 1
    let ripemd := if first == .ripemd160 then logical else if last == .ripemd160 then 1 else 0
    let w ← pay (calls + logical + (ripemd + 3) / 4) next.work
    let out ← compute e.ctx first last (calls == 2) (value.bytes next.cells.memory)
    writeBytes e {next with work := w} dst out

theorem keeps (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (op : UInt8) :
    KeepsSpan s (call e s ord dst op) := by
  apply keepsOperand
  intro v t
  apply keepBind
  rintro ⟨first,last⟩
  exact keepBind _ _ fun _ => keepBind _ _ fun _ => keepsWrite _ _ _ _

inductive Kind where | ripemd160 | sha1 | hash256 | hash160

def Kind.code : Kind → UInt8
  | .ripemd160 => 0x0c | .sha1 => 0x0d | .hash256 => 0x0e | .hash160 => 0x0f

private def Kind.first : Kind → Algorithm
  | .ripemd160 => .ripemd160 | .sha1 => .sha1 | _ => .sha256

private def Kind.last : Kind → Algorithm
  | .sha1 => .sha1 | .hash256 => .sha256 | _ => .ripemd160

private theorem compute_eq (k : Kind) (ctx : Context) (bs : Bytes) :
    compute ctx k.first k.last (k.first == .sha256) bs = hashValue ctx k.code bs := by
  cases k <;> simp [compute, Kind.code, Kind.first, Kind.last, hashValue, Digest.call_eq,
    Algorithm.width, Algorithm.run]

theorem call_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (k : Kind)
    (a : UInt8) (tail : Bytes) (frame : ExecFrame) (offset : Nat) {max budget : Nat}
    (good : Valid e s max budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = a :: tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail max budget) (call e s ord dst k.code)
      (policy e.ctx frame offset dst [k.code,a] (view e s)) := by
  have step : policy e.ctx frame offset dst [k.code,a] (view e s) = (do
      let bs ← (view e s).source (ord.map UInt8.toNat) a
      let vm ← (view e s).debit (policyHashWork k.code bs.length)
      vm.write dst (← hashValue e.ctx k.code bs)) := by rw [ordinal]; cases k <;> rfl
  rw [step]
  apply withOperand_eq e.fetch e s ord e.sized good wire
  intro code v bs endCode valid iv ex bound
  have select : plan k.code = some (k.first,k.last) := by cases k <;> rfl
  simp only [select, bind, Option.bind_some, borrowLen_eq iv, ex, Digest.blocks_eq e.abi bs.length (by omega)]
  generalize nEq : ((bs.length + 72) / 64) = n
  have cost :
      let calls := if k.first == .sha256 then 2 else 1
      let logical := n + calls - 1
      let ripemd := if k.first == .ripemd160 then logical else if k.last == .ripemd160 then 1 else 0
      calls + logical + (ripemd + 3) / 4 = policyHashWork k.code bs.length := by
    cases k <;> simp [Kind.first, Kind.last, Kind.code, policyHashWork, nEq] <;> omega
  have twice : (((if k.first == .sha256 then 2 else 1) : Nat) == 2) = (k.first == .sha256) := by
    cases k <;> rfl
  rw [cost, twice, compute_eq]
  apply relBind (pay_eq e {s with code} _ valid small)
  intro w vm h
  rw [← h.2]
  cases hashValue e.ctx k.code bs with
  | none => exact .none
  | some out => simpa only [endCode, Option.bind_some] using writeBytes_eq e {s with code, work := w} dst out h.1

end RegScript.CSource.PolicyExec.Hash
