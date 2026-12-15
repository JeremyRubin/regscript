import RegScript.CSourceDigest
import RegScript.CSourceValueFields
import RegScript.CHashRounds
import RegScript.SLHPath

namespace RegScript.CSource.HashExec
open VM

def digestN (ctx : Context) (parts : List Bytes) (width : Nat) : Option Bytes :=
  (Digest.call ctx .sha256 parts).map (List.take width)

theorem digestN_eq (ctx : Context) (parts : List Bytes) (width : Nat) :
    digestN ctx parts width = hashN ctx width parts.flatten := by
  unfold digestN
  rw [Digest.call_eq]
  by_cases size : (ctx.sha256 parts.flatten).length = 32 <;>
    simp [hashN, Digest.Algorithm.run, Digest.Algorithm.width, size, guard, failure]

private def readLines (limit : Nat) := [
  "static _Bool read_integer(RsSpan data, uint64_t *value) {",
  "    if (data.len > " ++ toString limit ++ ")",
  "        return 0;",
  "    *value = 0;",
  "    for (size_t i = 0; i < data.len; ++i)",
  "        *value = (*value << 8) | data.data[i];",
  "    return 1;",
  "}"]

private def readBody : {n : Nat // (cHandlerLines! "hash.c" "read_integer") = readLines n} :=
  ⟨8, by decide +kernel⟩

private def roundLines (limit : Nat) (fortified : Bool) := [
  "static _Bool digest_chain(Machine *m, RsSpan parts[64], size_t count, RsSpan state, unsigned int start, unsigned int end, unsigned int width, uint8_t out[32]) {",
  "    uint8_t counter[" ++ toString limit ++ "] = {0}, next[32];",
  "    parts[count] = (RsSpan){counter, width};",
  "    parts[count + 1] = state;",
  "    for (unsigned int j = start; j < end; ++j) {",
  "        counter[width - 1] = (uint8_t)j;",
  "        if (!digest(m, RS_SHA256, parts, count + 2, next))",
  "            return 0;",
  if fortified then "        __builtin___memcpy_chk(out, next, state.len, __builtin_object_size(out, 0));" else "        memcpy(out, next, state.len);",
  "        parts[count + 1] = (RsSpan){out, state.len};",
  "    }",
  "    return 1;",
  "}"]

def roundBody : {n : Nat // (cHandlerLines! "hash.c" "digest_chain") = roundLines n true ∨
    (cHandlerLines! "hash.c" "digest_chain") = roundLines n false} :=
  ⟨8, by decide +kernel⟩

private def chainLines (extra : Nat) := [
  "static _Bool chain(Machine *m, Reader *r, unsigned int dst) {",
  "    RsSpan state, start_bytes, parts[64];",
  "    uint8_t end, widths, out[32];",
  "    uint64_t start;",
  "    size_t count;",
  "    if (!rs_operand(m, r, &state) || !rs_operand(m, r, &start_bytes) || !rs_byte(r, &end) || !rs_byte(r, &widths) || !read_integer(start_bytes, &start) || !rs_segments(m, r, parts, &count))",
  "        return 0;",
  "    unsigned int width = 1 + (widths >> 5), size = 1 + (widths & 31);",
  "    size_t prefix = total_length(parts, count);",
  "    if (count > " ++ toString extra ++ " || prefix + width + size > 1024 || state.len != size || start > end)",
  "        return 0;",
  "    unsigned int rounds = end - (unsigned int)start;",
  "    size_t work = m->deques ? declared_chain_work(prefix, count, width, size, rounds) : chain_work(prefix, count, width, size, rounds);",
  "    if (!debit(m, work))",
  "        return 0;",
  "    if (!rounds)",
  "        return rs_write_value(m, dst, state);",
  "    _Bool ok = m->v->chain ? m->v->chain(m->v->user, parts, count, state, (unsigned int)start, end, width, out) : digest_chain(m, parts, count, state, (unsigned int)start, end, width, out);",
  "    if (!ok)",
  "        return 0;",
  "    m->result.hash_calls += rounds;",
  "    m->result.hash_blocks += (uint32_t)(rounds * blocks(prefix + width + size));",
  "    return rs_write_value(m, dst, (RsSpan){out, size});",
  "}"]

def chainBody : {n : Nat // (cHandlerLines! "hash.c" "chain") = chainLines n} :=
  ⟨62, by decide +kernel⟩

/-- hash.c loads its unsigned index by the same word shift and byte OR
as read_uint, rejecting any input wider than the machine word. -/
def readInteger (bs : Bytes) : Option UInt64 :=
  if bs.length ≤ readBody.val then some (BaseValue.readUint bs) else none

theorem readInteger_eq (bs : Bytes) : (readInteger bs).map UInt64.toNat =
    if bs.length ≤ 8 then some (unsigned bs) else none := by
  by_cases bound : bs.length ≤ 8 <;> simp [readInteger, readBody, bound, BaseValue.readUint_eq]

def counterWidth (packed : UInt8) := 1 + (packed.toNat >>> 5)
def nodeSize (packed : UInt8) := 1 + (packed.toNat &&& 31)

theorem width_eq (packed : UInt8) : counterWidth packed = packed.toNat / 32 + 1 := by
  simp [counterWidth, Nat.shiftRight_eq_div_pow, Nat.add_comm]

theorem node_eq (packed : UInt8) : nodeSize packed = packed.toNat % 32 + 1 := by
  rw [nodeSize, show 31 = 2^5-1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm]

def rounds (ctx : Context) (parts : List Bytes) (width size first : Nat) :
    Nat → Bytes → Option Bytes
  | 0, state => some state
  | n+1, state => do
    let counter := (List.replicate roundBody.val (0 : UInt8)).take (width-1) ++ [first.toUInt8]
    let next ← digestN ctx (parts ++ [counter,state]) size
    rounds ctx parts width size (first+1) n next

theorem rounds_eq (ctx : Context) (parts : List Bytes) (width size first n : Nat) (state : Bytes)
    (positive : 1 ≤ width) (width8 : width ≤ roundBody.val) (endBound : first+n ≤ 255) :
    rounds ctx parts width size first n state = chainRounds ctx parts.flatten width size first n state := by
  induction n generalizing first state with
  | zero => rfl
  | succ n ih =>
    have cast : first.toUInt8.toNat = first := Nat.mod_eq_of_lt (by omega)
    have counter := VM.CCrypto.chain_counter first.toUInt8 (width-1)
    rw [cast, Nat.sub_add_cancel positive] at counter
    simp only [rounds, List.take_replicate, Nat.min_eq_left (by omega : width-1 ≤ roundBody.val),
      chainRounds, digestN_eq, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, ← counter, List.append_assoc]
    exact congrArg (Option.bind _) (funext fun next => ih _ _ (by omega))

end RegScript.CSource.HashExec

namespace RegScript.CSource.HashExec.PathInput
open VM

private def lines (limit : Nat) (maxWord nullPtr : String) (fortified : Bool) : List String := [
  "static _Bool path(Machine *m, Reader *r, unsigned int dst) {",
  "    RsSpan prefix, index_bytes, node, siblings;",
  "    uint8_t mode, widths, selector;",
  "    uint64_t index;",
  "    if (!rs_operand(m, r, &prefix) || !rs_operand(m, r, &index_bytes) || !read_integer(index_bytes, &index) || !rs_byte(r, &mode) || !rs_byte(r, &widths) || !rs_byte(r, &selector))",
  "        return 0;",
  "    unsigned int width = 1 + (widths >> 5), size = 1 + (widths & 31);",
  "    unsigned int depth = mode & 127, leaf = mode >> 7;",
  "    if (index > (" ++ maxWord ++ " >> (8 * (8 - width))))",
  "        return 0;",
  "    if (selector == 255) {",
  "        if (!rs_take(&m->stream, size, &node))",
  "            return 0;",
  "    } else if (!rs_source(m, selector, &node)) {",
  "        return 0;",
  "    }",
  "    if (node.len != size || !rs_take(&m->stream, depth * size, &siblings))",
  "        return 0;",
  "    size_t preimage = prefix.len + 2 * width + 2 * size;",
  "    size_t logical_blocks = path_blocks(preimage, size, depth, leaf);",
  "    size_t work = m->deques ? declared_path_work(preimage, depth, leaf) : path_work(logical_blocks, depth, leaf);",
  "    if (preimage > " ++ toString limit ++ " || !debit(m, work))",
  "        return 0;",
  "    uint8_t height_bytes[8] = {0}, address[8], out[32], current[32];",
  "    RsSpan parts[5] = {prefix, {height_bytes, width}, {address, width}, node, {" ++ nullPtr ++ ", 0}};",
  "    if (leaf) {",
  "        put_be(address, width, index);",
  "        if (!digest(m, RS_SHA256, parts, 4, out))",
  "            return 0;",
  (if fortified then "        __builtin___memcpy_chk(current, out, size, __builtin_object_size(current, 0));" else "        memcpy(current, out, size);"),
  "        node = (RsSpan){current, size};",
  "    }",
  "    for (unsigned int h = 1; h <= depth; ++h) {",
  "        RsSpan sibling = {siblings.data + (h - 1) * size, size};",
  "        _Bool right = (index & 1U) != 0;",
  "        parts[3] = right ? sibling : node;",
  "        parts[4] = right ? node : sibling;",
  "        index >>= 1;",
  "        height_bytes[width - 1] = (uint8_t)h;",
  "        put_be(address, width, index);",
  "        if (!digest(m, RS_SHA256, parts, 5, out))",
  "            return 0;",
  (if fortified then "        __builtin___memcpy_chk(current, out, size, __builtin_object_size(current, 0));" else "        memcpy(current, out, size);"),
  "        node = (RsSpan){current, size};",
  "    }",
  "    m->result.hash_calls += depth + leaf;",
  "    m->result.hash_blocks += (uint32_t)logical_blocks;",
  "    return rs_write_value(m, dst, node);",
  "}"]

def limit : {n : Nat // ["18446744073709551615ULL", "18446744073709551615UL",
    "(18446744073709551615ULL)", "(18446744073709551615UL)"].any
    (fun word => ["((void *)0)", "((void *)0L)"].any fun ptr => [true,false].any fun fort =>
      cHandlerLines! "hash.c" "path" == lines n word ptr fort) = true} :=
  ⟨1024, by decide +kernel⟩

end RegScript.CSource.HashExec.PathInput
