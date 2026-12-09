import RegScript.CSourceBaseHashVector
import RegScript.CSourceBaseValueJoinBits
import RegScript.CHashRounds

namespace RegScript.CSource.HashExec
open VM MixedExec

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

private def roundBody : {n : Nat // (cHandlerLines! "hash.c" "digest_chain") = roundLines n true ∨
    (cHandlerLines! "hash.c" "digest_chain") = roundLines n false} :=
  ⟨8, by decide +kernel⟩

private def costLines (width : Nat) := [
  "static size_t chain_work(size_t prefix, size_t parts, unsigned int width, unsigned int size, unsigned int rounds) {",
  "    size_t setup = 1 + units(parts + 2, " ++ toString width ++ ");",
  "    return rounds ? setup + prefix / 64 + rounds * blocks(prefix % 64 + width + size) : setup;",
  "}"]

private def costBody : {n : Nat // (cHandlerLines! "hash.c" "chain_work") = costLines n} :=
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
  "    if (!debit(m, chain_work(prefix, count, width, size, rounds)))",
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

private def chainBody : {n : Nat // (cHandlerLines! "hash.c" "chain") = chainLines n} :=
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

private def rounds (ctx : Context) (parts : List Bytes) (width size first : Nat) :
    Nat → Bytes → Option Bytes
  | 0, state => some state
  | n+1, state => do
    let counter := (List.replicate roundBody.val (0 : UInt8)).take (width-1) ++ [first.toUInt8]
    let next ← digestN ctx (parts ++ [counter,state]) size
    rounds ctx parts width size (first+1) n next

private theorem rounds_eq (ctx : Context) (parts : List Bytes) (width size first n : Nat) (state : Bytes)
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

/-- The accelerated callback may be installed by the embedding. Its
contract concerns only the digest iterations after the VM prechecks. -/
abbrev ChainHost := List Bytes → Bytes → Nat → Nat → Nat → Option Bytes

def ChainFaithful (ctx : Context) (backend : Option ChainHost) : Prop :=
  ∀ h, backend = some h → ∀ (parts : List Bytes) (state : Bytes) (first stop width : Nat),
    0 < width → width ≤ 8 → 0 < state.length → state.length ≤ 32 → first < stop → stop ≤ 255 →
      h parts state first stop width = chainRounds ctx parts.flatten width state.length first (stop-first) state

private def compute (ctx : Context) (backend : Option ChainHost) (parts : List Bytes) (state : Bytes)
    (first stop width : Nat) : Option Bytes :=
  if stop-first = 0 then some state else
    match backend with
    | some h => h parts state first stop width
    | none => rounds ctx parts width state.length first (stop-first) state

private theorem compute_eq (ctx : Context) (backend : Option ChainHost) (faithful : ChainFaithful ctx backend)
    (parts : List Bytes) (state : Bytes) (first stop width : Nat) (w1 : 0 < width)
    (w8 : width ≤ 8) (sz : 0 < state.length) (sz32 : state.length ≤ 32)
    (lo : first ≤ stop) (hi : stop ≤ 255) :
    compute ctx backend parts state first stop width =
      chainRounds ctx parts.flatten width state.length first (stop-first) state := by
  unfold compute
  split
  · rename_i zero; rw [zero]; rfl
  · rename_i nonzero
    cases backend with
    | some h => exact faithful h rfl parts state first stop width w1 w8 sz sz32 (by omega) hi
    | none => exact rounds_eq _ _ _ _ _ _ _ w1 w8 (by omega)

private def chainCost (abi : Charge.SizeABI) (pre count width size n : Nat) :=
  let setup := 1 + Charge.spanUnits abi (count+2) costBody.val
  if n = 0 then setup else setup + pre/64 + n * Digest.blocks abi (pre%64+width+size)

private theorem chainCost_eq (abi : Charge.SizeABI) (pre count width size n : Nat)
    (parts : count ≤ 62) (w : width ≤ 8) (sz : size ≤ 32) :
    chainCost abi pre count width size n = let setup := 1 + units (count+2)
      if n == 0 then setup else setup + pre/64 + n * VM.blocks (pre%64+width+size) := by
  have cost := Digest.blocks_eq abi (pre%64+width+size) (by omega)
  simp [chainCost, costBody, Charge.spanUnits_eq abi _ (by omega : count+2 ≤ 520), cost, VM.blocks]

def chainWith (backend : Option ChainHost) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (dst : Nat) : Option (State σ) := do
  let (state,r) ← BaseValue.operand e.fetch e s ord s.code
  let (startBytes,r) ← BaseValue.operand e.fetch e s ord r
  let (stop,r) ← Reader.byte? e.program r
  let (packed,code) ← Reader.byte? e.program r
  let first ← (readInteger startBytes).map UInt64.toNat
  let (parts, done) ← Segments.call e {s with code} ord
  let width := counterWidth packed
  let size := nodeSize packed
  let n := totalLength e.abi parts
  guard (parts.length ≤ chainBody.val ∧ n+width+size ≤ 1024 ∧ state.length = size ∧ first ≤ stop.toNat)
  let paid ← BaseValue.pay done (chainCost e.abi n parts.length width size (stop.toNat-first))
  let out ← compute e.ctx backend parts state first stop.toNat width
  BaseValue.put e paid done.code dst out

def chain (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :=
  chainWith none e s ord dst

private theorem resolved (e : Env σ) (ord : Option UInt8) (dst : Nat)
    (src addr stop packed count : UInt8) (sels state start : Bytes) (st : Machine)
    (ss : st.source (ord.map UInt8.toNat) src = some state)
    (sa : st.source (ord.map UInt8.toNat) addr = some start) :
    VM.chain e.ctx (ord.map UInt8.toNat) dst src addr stop packed count sels st = (do
      let first ← (readInteger start).map UInt64.toNat
      let (parts, done) ← VM.segments st (ord.map UInt8.toNat) count sels
      let width := counterWidth packed
      let size := nodeSize packed
      let n := parts.flatten.length
      guard (parts.length ≤ 62 ∧ n+width+size ≤ 1024 ∧ state.length = size ∧ first ≤ stop.toNat)
      let paid ← done.debit (chainCost e.abi n parts.length width size (stop.toNat-first))
      let out ← chainRounds e.ctx parts.flatten width size first (stop.toNat-first) state
      paid.write dst out) := by
  rw [readInteger_eq]
  have w1 : 0 < counterWidth packed := by rw [width_eq]; omega
  have bound := packed.toNat_lt
  have w8 : counterWidth packed ≤ 8 := by rw [width_eq]; omega
  have sz32 : nodeSize packed ≤ 32 := by rw [node_eq]; omega
  have le := Nat.pow_le_pow_right (n := 256) (by decide) w1
  have endFits : stop.toNat ≤ 256^counterWidth packed := by have := stop.toNat_lt; omega
  simp only [VM.chain, ss, sa, bind, Option.bind_some, ← width_eq, ← node_eq,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, endFits, and_true]
  by_cases short : start.length ≤ 8
  · simp only [short, ↓reduceIte, and_true, Option.bind_some]
    cases sig : VM.segments st (ord.map UInt8.toNat) count sels with
    | none =>
      by_cases valid : state.length = nodeSize packed ∧ unsigned start ≤ stop.toNat <;>
        simp [guard, valid, failure]
    | some pair =>
      obtain ⟨parts,done⟩ := pair
      simp only [Option.bind_some]
      by_cases stateOk : state.length = nodeSize packed <;> by_cases first : unsigned start ≤ stop.toNat
      all_goals try (solve | simp [guard, stateOk, first, failure])
      by_cases countOk : parts.length ≤ 62
      · have slots : parts.length+2 ≤ 64 := by omega
        simp [guard, slots, stateOk, first, countOk, chainCost_eq _ _ _ _ _ _ countOk w8 sz32, failure]
      · have slots : ¬parts.length+2 ≤ 64 := by omega
        simp [guard, slots, countOk, stateOk, first, failure]
  · simp [short, guard, failure]

theorem chainWith_eq (backend : Option ChainHost) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (header src addr stop packed count : UInt8) (sels : Bytes) (family : header.toNat / 16 = 14)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (faithful : ChainFaithful e.ctx backend) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = src :: addr :: stop :: packed :: count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (chainWith backend e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header (src :: addr :: stop :: packed :: count :: sels) (view e s)) := by
  obtain ⟨_, l₁,r₁⟩ := BaseValue.advance good.1 wire
  obtain ⟨_, l₂,r₂⟩ := BaseValue.advance l₁ r₁
  obtain ⟨rs,l₃,r₃⟩ := BaseValue.advance l₂ r₂
  obtain ⟨rp,l₄,r₄⟩ := BaseValue.advance l₃ r₃
  simp only [base, family]
  unfold chainWith
  rw [BaseValue.operand_eq e.fetch e s e.sized ord good good.1 wire]
  cases a : (view e s).source (ord.map UInt8.toNat) src with
  | none => simp [VM.chain, a]
  | some state =>
    simp only [Option.map_some, bind, Option.bind_some]
    rw [BaseValue.operand_eq e.fetch e s e.sized ord good l₁ r₁]
    cases b : (view e s).source (ord.map UInt8.toNat) addr with
    | none => simp [VM.chain, a, b]
    | some start =>
      simp only [Option.map_some, Option.bind_some, rs, rp]
      rw [resolved e ord _ _ _ _ _ _ _ _ _ _ a b]
      cases read : (readInteger start).map UInt64.toNat with
      | none => exact .none
      | some first =>
        simp only [bind, Option.bind_some]
        let next := {s with code := (((s.code.skip 1).skip 1).skip 1).skip 1}
        have fresh : Valid e next sizeMax budget := ⟨l₄,good.2⟩
        have seg := Segments.call_eq e next ord count sels tail fresh small size r₄
        change Option.Rel _ _ (VM.segments (view e s) _ _ _) at seg
        change Option.Rel _ ((Segments.call e next ord).bind _) _
        cases lhs : Segments.call e next ord <;> rw [lhs] at seg
        all_goals
          cases rhs : VM.segments (view e s) (ord.map UInt8.toNat) count sels <;> rw [rhs] at seg
          all_goals cases seg
        case none.none.none => exact .none
        case some.some.some phys logical rel =>
          obtain ⟨parts,done⟩ := phys
          obtain ⟨vs,m⟩ := logical
          obtain ⟨rfl, suffix, _, valid, rfl⟩ := rel
          have limits := Segments.bounds e s ord count sels good rhs
          dsimp (config := {instances := true}) only [Option.bind_some, chainBody]
          rw [totalLength_eq _ _ limits.1 limits.2]
          by_cases geometry : parts.length ≤ 62 ∧ parts.flatten.length+counterWidth packed+nodeSize packed ≤ 1024 ∧
              state.length = nodeSize packed ∧ first ≤ stop.toNat
          · simp only [guard, if_pos geometry, pure, Option.bind_some]
            have charge := BaseValue.pay_eq e done
              (chainCost e.abi parts.flatten.length parts.length (counterWidth packed) (nodeSize packed)
                (stop.toNat-first)) valid small
            cases pay : BaseValue.pay done _ <;> rw [pay] at charge
            all_goals
              cases debit : (view e done).debit _ <;> rw [debit] at charge
              all_goals cases charge
            case none.none.none => exact .none
            case some.some.some paid _ agree =>
              obtain ⟨_,ok,rfl⟩ := agree
              have bound := packed.toNat_lt
              have hs := geometry.2.2.1
              rw [compute_eq _ _ faithful _ _ _ _ _ (by rw [width_eq]; omega) (by rw [width_eq]; omega)
                (by rw [hs,node_eq]; omega) (by rw [hs,node_eq]; omega) geometry.2.2.2
                (Nat.le_of_lt_succ stop.toNat_lt), hs]
              cases value : chainRounds e.ctx parts.flatten (counterWidth packed) (nodeSize packed) first
                  (stop.toNat-first) state with
              | none => exact .none
              | some out => exact BaseValue.put_eq e _ _ _ _ ok valid.1 suffix
          · simp only [guard, if_neg geometry]; exact .none

theorem chain_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (header src addr stop packed count : UInt8)
    (sels : Bytes) (family : header.toNat / 16 = 14) (tail : Bytes) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = src :: addr :: stop :: packed :: count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (chain e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header (src :: addr :: stop :: packed :: count :: sels) (view e s)) :=
  chainWith_eq none e s ord _ _ _ _ _ _ _ family tail good small (by intro h eq; contradiction) size wire

theorem chainWith_len {backend : Option ChainHost} {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : chainWith backend e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [chainWith, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, a, _, _, b, _, _, stop, _, _, packed, _, _, _, _, seg, _, _, _, _, _, _, put⟩ := done
  exact (BaseValue.put_len put).trans ((Segments.call_len seg).trans ((BaseValue.byte_len packed).trans
    ((BaseValue.byte_len stop).trans ((BaseValue.operand_len b).trans (BaseValue.operand_len a)))))

theorem chain_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : chain e s ord dst = some next) : next.code.len = s.code.len := chainWith_len done

end RegScript.CSource.HashExec
