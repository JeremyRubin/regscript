import RegScript.CSourceBaseHashChain

namespace RegScript.CSource.NativeHashChain
open VM HashExec

private def cryptoLines (name file : String) : IO (List String) := do
  let pkgConfig := (← IO.getEnv "PKG_CONFIG").getD "pkg-config"
  let p ← IO.Process.output {cmd := pkgConfig, args := #["--cflags", "libcrypto"]}
  unless p.exitCode == 0 do throw <| IO.userError s!"OpenSSL headers unavailable: {p.stderr}"
  IO.FS.withTempFile fun out rsp => do
    out.putStr p.stdout
    out.flush
    return (← clangDefinition name file "openssl_hash.c" #["@" ++ rsp.toString]).splitOn "\n"

elab "opensslHashLines!" name:str : term => do
  return Lean.toExpr (← cryptoLines name.getString (← Lean.getFileName))

private def prefixLines (skipEmpty : Bool) := [
  "static _Bool sha256_prefix(SHA256_CTX *ctx, const RsSpan *parts, size_t count) {", "    if (!SHA256_Init(ctx))",
  "        return 0;", "    for (size_t i = 0; i < count; ++i)",
  "        if (" ++ (if skipEmpty then "parts[i].len && " else "") ++ "!SHA256_Update(ctx, parts[i].data, parts[i].len))",
  "            return 0;", "    return 1;", "}"]

private def prefixBody : {b : Bool // opensslHashLines! "sha256_prefix" = prefixLines b} :=
  ⟨true, by decide +kernel⟩

private def chainLines (limit : Nat) (fortified : Bool) := [
  "_Bool rs_openssl_chain(void *user, const RsSpan *prefix, size_t count, RsSpan state, unsigned int start, unsigned int end, unsigned int counter_width, uint8_t *out) {",
  "    (void)user;",
  "    if (!counter_width || counter_width > 8 || !state.len || state.len > 32 || start > end || end > " ++ toString limit ++ ")",
  "        return 0;", "    uint8_t counter[8] = {0}, digest[32];", "    SHA256_CTX prepared;",
  "    if (start < end && !sha256_prefix(&prepared, prefix, count))", "        return 0;",
  if fortified then "    __builtin___memcpy_chk(digest, state.data, state.len, __builtin_object_size(digest, 0));"
  else "    memcpy(digest, state.data, state.len);",
  "    for (unsigned int i = start; i < end; ++i) {", "        SHA256_CTX round = prepared;",
  "        counter[counter_width - 1] = (uint8_t)i;",
  "        if (!SHA256_Update(&round, counter, counter_width) || !SHA256_Update(&round, digest, state.len) || !SHA256_Final(digest, &round))",
  "            return 0;", "    }",
  if fortified then "    __builtin___memcpy_chk(out, digest, state.len, __builtin_object_size(out, 0));"
  else "    memcpy(out, digest, state.len);",
  "    return 1;", "}"]

private def chainBody : {n : Nat // opensslHashLines! "rs_openssl_chain" = chainLines n true ∨
    opensslHashLines! "rs_openssl_chain" = chainLines n false} := ⟨255, by decide +kernel⟩

/-- A handle is the value of a copyable SHA256_CTX. Each update returns
the value of that particular context after the call. -/
structure SHA256 (H : Type) where
  init : Option H
  update : H → Bytes → Option H
  finish : H → Option (Digest.Output .sha256)

/-- The incremental SHA primitive represents the ordered bytes seen so
far and finalizes to the same 32-byte result as the transaction context. -/
structure Implements (sha : SHA256 H) (ctx : Context) where
  represents : H → Bytes → Prop
  init : ∃ h, sha.init = some h ∧ represents h []
  update : ∀ h pre bytes, represents h pre →
    ∃ next, sha.update h bytes = some next ∧ represents next (pre ++ bytes)
  finish : ∀ h pre, represents h pre →
    (sha.finish h).map Subtype.val = Digest.call ctx .sha256 [pre]

private def prepare (sha : SHA256 H) : List Bytes → H → Option H
  | [], h => some h
  | b :: bs, h => do
    let next ← if prefixBody.val && b.isEmpty then some h else sha.update h b
    prepare sha bs next

private theorem prepare_eq (sha : SHA256 H) (ctx : Context) (law : Implements sha ctx)
    (parts : List Bytes) (h : H) (pre : Bytes) (seen : law.represents h pre) :
    ∃ ready, prepare sha parts h = some ready ∧ law.represents ready (pre ++ parts.flatten) := by
  induction parts generalizing h pre with
  | nil => exact ⟨h,rfl,by simpa using seen⟩
  | cons b parts ih =>
    cases b with
    | nil => simpa [prepare, prefixBody] using ih h pre seen
    | cons v vs =>
      obtain ⟨next, ok, more⟩ := law.update h pre (v :: vs) seen
      simpa [prepare, prefixBody, ok, List.append_assoc] using ih next _ more

private def rounds (sha : SHA256 H) (prepared : H) (width size first : Nat) : Nat → Bytes → Option Bytes
  | 0, state => some (state.take size)
  | n+1, state => do
    let counter := List.replicate (width-1) (0 : UInt8) ++ [first.toUInt8]
    let round ← sha.update prepared counter
    let round ← sha.update round (state.take size)
    let digest ← sha.finish round
    rounds sha prepared width size (first+1) n digest.val

private theorem rounds_eq (sha : SHA256 H) (ctx : Context) (law : Implements sha ctx)
    (prepared : H) (pre : Bytes) (seen : law.represents prepared pre)
    (width size first n : Nat) (state : Bytes) (w : 0 < width) (bound : first+n ≤ 255) :
    rounds sha prepared width size first n state = chainRounds ctx pre width size first n (state.take size) := by
  induction n generalizing first state with
  | zero => rfl
  | succ n ih =>
    have cast : first.toUInt8.toNat = first := Nat.mod_eq_of_lt (by omega)
    have counter := VM.CCrypto.chain_counter first.toUInt8 (width-1)
    rw [cast, Nat.sub_add_cancel w] at counter
    obtain ⟨a, one, counterState⟩ := law.update prepared pre (bigEndian first width) seen
    obtain ⟨b, two, stateBytes⟩ := law.update a _ (state.take size) counterState
    have digest := law.finish b _ stateBytes
    have result := digestN_eq ctx [pre ++ bigEndian first width ++ state.take size] size
    simp only [digestN, ← digest, List.flatten_cons, List.flatten_nil, List.append_nil] at result
    simp only [rounds, chainRounds, ← counter, one, two, bind, Option.bind_some, ← result]
    cases final : sha.finish b with
    | none => rfl
    | some d => exact ih _ _ (by omega)

def call (sha : SHA256 H) : ChainHost := fun parts state first stop width => do
  guard (0 < width ∧ width ≤ 8 ∧ 0 < state.length ∧ state.length ≤ 32 ∧ first ≤ stop ∧ stop ≤ chainBody.val)
  if first < stop then
    let h ← sha.init
    let prepared ← prepare sha parts h
    rounds sha prepared width state.length first (stop-first) state
  else return state

theorem faithful (sha : SHA256 H) (ctx : Context) (law : Implements sha ctx) :
    ChainFaithful ctx (some (call sha)) := by
  rintro h eq
  cases eq
  intro parts state first stop width w1 w8 s1 s32 active last
  obtain ⟨start,init,empty⟩ := law.init
  obtain ⟨prepared, saved, seen⟩ := prepare_eq sha ctx law parts start [] empty
  have run := rounds_eq sha ctx law prepared parts.flatten (by simpa using seen)
    width state.length first (stop-first) state w1 (by omega)
  simpa [call, chainBody, w1, w8, s1, s32, Nat.le_of_lt active, last, active, guard, init, saved] using run

/-- Install the accelerated production callback after discharging only
its incremental SHA256 library boundary. -/
theorem chain_eq (e : MixedExec.Env σ) (s : MixedExec.State σ) (ord : Option UInt8) (sha : SHA256 H)
    (law : Implements sha e.ctx) (header src addr stop packed count : UInt8)
    (sels : Bytes) (family : header.toNat / 16 = 14) (tail : Bytes) {sizeMax budget : Nat}
    (good : MixedExec.Valid e s sizeMax budget) (small : budget < 2^32) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = src :: addr :: stop :: packed :: count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ MixedExec.Valid e next sizeMax budget ∧
      MixedExec.view e next = vm) (chainWith (some (call sha)) e s ord (header.toNat % 16))
      (base e.ctx 0 (ord.map UInt8.toNat) header (src :: addr :: stop :: packed :: count :: sels) (MixedExec.view e s)) :=
  chainWith_eq _ e s ord _ _ _ _ _ _ _ family tail good small (faithful sha e.ctx law) size wire

end RegScript.CSource.NativeHashChain
