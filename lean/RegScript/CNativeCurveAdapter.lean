import RegScript.CSourceFrontend
import RegScript.CSourceCurves
import RegScript.CurveWord

namespace RegScript.CSource.NativeCurves
open VM Curves

/-- Optional native build. Use the same pkg-config packages as interpreter/Makefile.
A Clang response file preserves quoted include paths and other compiler flags. -/
private def nativeLines (name file : String) : IO (List String) := do
  let pkgConfig := (← IO.getEnv "PKG_CONFIG").getD "pkg-config"
  let p ← IO.Process.output {cmd := pkgConfig, args := #["--cflags", "libcrypto", "libsecp256k1"]}
  unless p.exitCode == 0 do throw <| IO.userError s!"native curve headers unavailable: {p.stderr}"
  IO.FS.withTempFile fun out rsp => do
    out.putStr p.stdout
    out.flush
    let text ← clangDefinition name file "native_curve.c" #["@" ++ rsp.toString]
    return text.splitOn "\n"

elab "nativeCurveLines!" name:str : term => do
  return Lean.toExpr (← nativeLines name.getString (← Lean.getFileName))

/-- Backend scratch, points and groups are opaque, valid handles. Closing a
successfully opened curve frees its owned resources. Observations here are
the callback status and the only output word on a completed check. -/
structure Prepared (H : Type) where
  id : Int
  width : Nat
  group : H
  publicPoint : H
  nonce : H
  field : H
  fieldCtx : H

structure Backend (H : Type) where
  openCurve : Option CurveArg → Option (Prepared H)
  explicitDomain : Bytes → Bool
  secp : Bytes → Bytes → Bytes → Bool
  p521 : H → H → H → H → Bytes → Bytes → Bytes → Int
  equation : H → Nat → Bytes → Bytes → Bytes → Int

private inductive Operand where | key | sig | msg

private def Operand.name : Operand → String
  | .key => "key" | .sig => "sig" | .msg => "msg"

private def Operand.get (k s m : Bytes) : Operand → Bytes
  | .key => k | .sig => s | .msg => m

private structure Order where
  first : Operand
  second : Operand
  third : Operand

private def usual : Order := ⟨.key, .sig, .msg⟩

private def Order.args (o : Order) (suffix : String) : String :=
  String.intercalate ", " ([o.first, o.second, o.third].map (fun x => x.name ++ suffix))

private def Order.call (o : Order) (f : Bytes → Bytes → Bytes → α) (k s m : Bytes) : α :=
  f (o.first.get k s m) (o.second.get k s m) (o.third.get k s m)

private structure Check where
  factor : Nat
  msgBytes : Nat
  secpId : Int
  p521Id : Int
  secpArgs : Order
  p521Args : Order
  equationArgs : Order
  failBelow : Int

private def Check.lines (b : Check) : List String := [
  "_Bool rs_native_curve_check(RsNativeCurve *c, RsSpan key, RsSpan sig, RsSpan msg, _Bool *valid) {",
  s!"    if (!c || !valid || key.len != c->width || sig.len != {b.factor} * c->width || msg.len != {b.msgBytes})",
  "        return 0;", "    int result;", "    if (c->id == " ++ toString b.secpId ++ ") {",
  "        result = secp_verify(" ++ b.secpArgs.args "" ++ ");",
  "    } else if (c->id == " ++ toString b.p521Id ++ ") {",
  "        result = p521_verify(c->p521, c->public, c->nonce, c->ctx, " ++ b.p521Args.args ".data" ++ ");",
  "    } else {", "        result = explicit_verdict(&c->explicit_curve, " ++ b.equationArgs.args "" ++ ");",
  "    }", s!"    if (result < {b.failBelow})", "        return 0;", "    *valid = result != 0;", "    return 1;", "}"]

private structure CheckBody where
  code : Check
  source : nativeCurveLines! "rs_native_curve_check" = code.lines
  prepared : nativeCurveLines! "RsNativeCurve" = [
    "struct RsNativeCurve {", "    int id;", "    unsigned int width;", "    BN_CTX *ctx;",
    "    RsExplicitCurve explicit_curve;",
    "    EC_GROUP *p521;", "    EC_POINT *public;", "    EC_POINT *nonce;", "}"]
  descriptor : nativeCurveLines! "RsCurve" = [
    "struct {", "    int id;", "    unsigned int width;", "    RsSpan descriptor;", "}"]

private def checked : CheckBody :=
  ⟨⟨2, 32, 0, 1, usual, usual, usual, 0⟩, by decide +kernel, rfl, rfl⟩

private structure Direct where
  id : Int
  keyWidth : Nat
  sigWidth : Nat
  msgWidth : Nat
  explicitId : Int
  fastArgs : Order
  explicitArgs : Order
  fallbackArgs : Order

private def Direct.lines (b : Direct) : List String := [
  "_Bool rs_native_schnorr(void *user, const RsCurve *desc, RsSpan key, RsSpan sig, RsSpan msg, _Bool *valid) {",
  "    (void)user;", "    if (desc && desc->id == " ++ toString b.id ++ ") {",
  s!"        if (desc->width != {b.keyWidth} || key.len != {b.keyWidth} || sig.len != {b.sigWidth} || msg.len != {b.msgWidth} || !valid)",
  "            return 0;", "        *valid = secp_verify(" ++ b.fastArgs.args "" ++ ");",
  "        return 1;", "    }",
  "    if (desc && desc->id == " ++ toString b.explicitId ++ ") {",
  "        RsExplicitCurve curve;",
  "        if (!rs_explicit_prepare(&curve, desc->descriptor) || curve.width != desc->width)",
  "            return 0;",
  "        return rs_explicit_check(&curve, " ++ b.explicitArgs.args "" ++ ", valid);",
  "    }", "    RsNativeCurve *c = rs_native_curve_open(desc);",
  "    if (!c)", "        return 0;", "    _Bool ok = rs_native_curve_check(c, " ++ b.fallbackArgs.args "" ++ ", valid);",
  "    rs_native_curve_close(c);", "    return ok;", "}"]

private def direct : { b : Direct // nativeCurveLines! "rs_native_schnorr" = b.lines } :=
  ⟨⟨0, 32, 64, 32, -1, usual, usual, usual⟩, by decide +kernel⟩

private structure Decoder where
  radix : UInt32
  initial : UInt32

private def Decoder.lines (d : Decoder) : List String := [
  "static uint32_t field_word(const uint8_t *fields, unsigned int width, unsigned int index) {",
  "    const uint8_t *field = fields + index * width;", s!"    uint32_t word = {d.initial.toNat};",
  "    for (unsigned int i = 0; i < width; ++i)", s!"        word = word * {d.radix.toNat}U + field[i];",
  "    return word;", "}"]

private def decoding : { d : Decoder // nativeCurveLines! "field_word" = d.lines } :=
  ⟨⟨256, 0⟩, by decide +kernel⟩

private structure DomainBody where
  wordLimit : Nat
  fieldCount : Nat
  p : Fin 6
  a : Fin 6
  b : Fin 6
  x : Fin 6
  y : Fin 6
  n : Fin 6

private def DomainBody.lines (b : DomainBody) : List String :=
  let args := [b.p, b.a, b.b, b.x, b.y, b.n].map fun i => s!"field_word(fields, width, {i.val})"
  ["_Bool rs_native_domain(void *user, RsSpan descriptor) {", "    (void)user;",
  "    if (!descriptor.len || !descriptor.data)", "        return 0;", "    uint8_t width = descriptor.data[0];",
  "    if (width && width <= " ++ toString b.wordLimit ++ ") {",
  s!"        if (descriptor.len != 1U + {b.fieldCount}U * width)", "            return 0;",
  "        const uint8_t *fields = descriptor.data + 1;",
  "        return regscript_word_valid_domain(width, " ++ String.intercalate ", " args ++ ");", "    }",
  "    return rs_explicit_domain(descriptor);", "}"]

private def domainBody : { b : DomainBody // nativeCurveLines! "rs_native_domain" = b.lines } :=
  ⟨⟨4, 6, 0, 1, 2, 3, 4, 5⟩, by decide +kernel⟩

private def word (width : Nat) (fields : Bytes) (index : Fin 6) : UInt32 :=
  ((fields.drop (index.val * width)).take width).foldl
    (fun n b => n * decoding.val.radix + b.toUInt32) decoding.val.initial

/-- Every actual field_word read index is in bounds after the shape check. -/
theorem field_bounds (w : UInt8) (fields : Bytes) (size : fields.length = 6*w.toNat)
    (index : Fin 6) (i : Nat) (byte : i < w.toNat) : index.val * w.toNat + i < fields.length := by
  have room := Nat.mul_le_mul_right w.toNat (show index.val + 1 ≤ 6 from index.isLt)
  rw [Nat.add_mul, Nat.one_mul] at room
  omega

private theorem word_eq (w : UInt8) (fields : Bytes) (i : Fin 6) :
    word w.toNat fields i = CurveWord.fieldWord w.toNat fields i.val := by
  have decode (bs : Bytes) (acc : Nat) :
      bs.foldl (fun n b => n * decoding.val.radix + b.toUInt32) (UInt32.ofNat acc) =
        UInt32.ofNat (bs.foldl (fun n b => n*256 + b.toNat) acc) := by
    induction bs generalizing acc with
    | nil => rfl
    | cons b bs ih =>
      have promote : UInt32.ofNat b.toNat = b.toUInt32 := by
        apply UInt32.toNat.inj
        simp
      simpa only [List.foldl_cons, UInt32.ofNat_add, UInt32.ofNat_mul, promote, decoding, show UInt32.ofNat 256 = 256 from rfl] using ih (acc*256 + b.toNat)
  exact decode _ 0

/-- Signed arithmetic backends report operational failure with a negative
return and use zero to report a completed, invalid signature. The C
function writes the validity word only on the completed path. -/
def check (b : Backend H) (prepared : Option (Prepared H)) (outPresent : Bool)
    (key sig msg : Bytes) : Option Bool := do
  let c ← prepared
  let body := checked.code
  guard (outPresent && key.length == c.width && sig.length == body.factor * c.width && msg.length == body.msgBytes)
  let result : Int := if c.id = body.secpId then
      if body.secpArgs.call b.secp key sig msg then 1 else 0
    else if c.id = body.p521Id then
      body.p521Args.call (b.p521 c.group c.publicPoint c.nonce c.fieldCtx) key sig msg
    else body.equationArgs.call (b.equation c.field c.width) key sig msg
  guard (!(result < body.failBelow))
  return result != 0

def schnorr (b : Backend H) (desc : Option CurveArg) (outPresent : Bool) (key sig msg : Bytes) : Option Bool :=
  let code := direct.val
  if desc.any (fun d => d.id == code.id) then do
    let d ← desc
    guard (d.width == code.keyWidth && key.length == code.keyWidth && sig.length == code.sigWidth &&
      msg.length == code.msgWidth && outPresent)
    return code.fastArgs.call b.secp key sig msg
  else if desc.any (fun d => d.id == code.explicitId) then do
    let d ← desc
    let c ← b.openCurve (some d)
    guard (c.width == d.width)
    code.explicitArgs.call (check b (some c) outPresent) key sig msg
  else code.fallbackArgs.call (check b (b.openCurve desc) outPresent) key sig msg

/-- The provider's byte arrays denote valid borrowed spans. A missing data
pointer is also accepted here as an input and fails the initial guard. -/
def domain (b : Backend H) : Option Bytes → Bool
  | some (w :: fields) =>
    let code := domainBody.val
    if w != 0 && w.toNat ≤ code.wordLimit then
      fields.length == code.fieldCount * w.toNat &&
        CurveWord.validDomain w (word w.toNat fields code.p) (word w.toNat fields code.a)
          (word w.toNat fields code.b) (word w.toNat fields code.x) (word w.toNat fields code.y)
          (word w.toNat fields code.n)
    else b.explicitDomain (w :: fields)
  | _ => false

/-- Small explicit descriptors are validated by the standalone extracted
kernel. This includes truncated and overlong field arrays and requires
no assumptions about the native curve backend. -/
theorem domain_word (b : Backend H) (w : UInt8) (fields : Bytes) (pos : 0 < w.toNat) (small : w.toNat ≤ 4) :
    domain b (some (w :: fields)) =
      (fields.length == 6*w.toNat && validDomain w.toNat fields) := by
  have nz : w ≠ 0 := fun eq => by subst w; contradiction
  by_cases size : fields.length = 6*w.toNat
  · simpa [domain, domainBody, nz, small, size, word_eq, show (3 : Fin 6).val = 3 from rfl,
      show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl] using
      CurveWord.validDomain_eq w fields pos small size
  · simp [domain, domainBody, nz, small, beq_eq_false_iff_ne.mpr size]

def provider (b : Backend H) : Provider where
  domain descriptor := domain b (some descriptor)
  schnorr desc := schnorr b (some desc) true

def Prepared.geometry (c : Prepared H) : Int × Nat := (c.id, c.width)

/-- A completed arithmetic backend can return any nonnegative integer.
Only its zero/nonzero distinction reaches the validity output. -/
def Verdict (code : Int) (truth : Bool) : Prop := 0 ≤ code ∧ (code != 0) = truth

/-- Contracts for curve setup and the three lower-level arithmetic
entry points, on the inputs that reach them. All calls have valid borrowed
storage and complete without allocation or backend failure. -/
structure Arithmetic (b : Backend H) (ctx : Context) : Prop where
  namedOpen : (b.openCurve (some (curveArg (.named 1)))).map Prepared.geometry = some (1, 66)
  explicitOpen : ∀ (w : UInt8) fields, w.toNat ≠ 0 → w.toNat ≤ 66 → fields.length = 6*w.toNat →
    fields.head? ≠ some 0 →
    (b.openCurve (some ⟨-1, w.toNat, w :: fields⟩)).map Prepared.geometry =
      (if validDomain w.toNat fields then some (-1, w.toNat) else none)
  explicitDomain : ∀ (w : UInt8) fields, 4 < w.toNat → w.toNat ≤ 66 → fields.length = 6*w.toNat →
    b.explicitDomain (w :: fields) = validDomain w.toNat fields
  secp : ∀ k s m, k.length = 32 → s.length = 64 → m.length = 32 →
    b.secp k s m = ctx.schnorr (.named 0) k s m
  p521 : ∀ c k s m, b.openCurve (some (curveArg (.named 1))) = some c →
    k.length = 66 → s.length = 132 → m.length = 32 →
    Verdict (b.p521 c.group c.publicPoint c.nonce c.fieldCtx k s m) (ctx.schnorr (.named 1) k s m)
  equation : ∀ w fields c k s m, Reachable (.explicit w fields) →
    b.openCurve (some (curveArg (.explicit w fields))) = some c →
    k.length = w → s.length = 2*w → m.length = 32 →
    Verdict (b.equation c.field w k s m) (ctx.schnorr (.explicit w fields) k s m)

private theorem exists_prepared {opened : Option (Prepared H)} {id : Int} {w : Nat}
    (ok : opened.map Prepared.geometry = some (id,w)) :
    ∃ c, opened = some c ∧ c.id = id ∧ c.width = w := by
  cases opened with
  | none => contradiction
  | some c => simpa [Prepared.geometry] using ok

/-- An explicit Schnorr call only needs the successful preparation of
this descriptor and completed equation verdicts for this field. -/
theorem explicit_verifies (b : Backend H) (ctx : Context) (w : Nat) (fields : Bytes)
    (c : Prepared H) (opened : b.openCurve (some (curveArg (.explicit w fields))) = some c)
    (geometry : c.geometry = (-1, w))
    (equation : ∀ k s m : Bytes, k.length = w → s.length = 2*w → m.length = 32 →
      Verdict (b.equation c.field w k s m) (ctx.schnorr (.explicit w fields) k s m)) :
    Verifies (provider b) ctx (.explicit w fields) := by
  intro k s m pk sig msg
  change k.length = w at pk
  change s.length = 2*w at sig
  obtain ⟨tag, width⟩ := Prod.mk.inj geometry
  have verdict := equation k s m pk sig msg
  simp only [curveArg, Nat.toUInt8] at opened
  simp [provider, schnorr, curveArg, direct, usual, Order.call, Operand.get, check, checked, tag, width,
    opened, pk, sig, msg, guard, Int.not_lt.mpr verdict.1, verdict.2]

/-- Derive the VM's complete callback contract from setup and arithmetic.
The native wrappers choose the backend, pass its operands in order and
distinguish a completed invalid signature from an operational error. -/
theorem implements (b : Backend H) (ctx : Context) (host : Arithmetic b ctx) :
    Curves.Implements (provider b) ctx := by
  constructor
  · intro w fields nz bound len lead
    by_cases small : w.toNat ≤ 4
    · simp [provider, domain_word b w fields (Nat.pos_of_ne_zero nz) small, len]
    · simpa [provider, domain, domainBody, small] using
        host.explicitDomain w fields (Nat.lt_of_not_ge small) bound len
  · intro d k s m live pk sig msg
    cases d with
    | named id =>
      have casesId : id = 0 ∨ id = 1 := by
        by_cases zero : id.val = 0
        · exact .inl (Fin.ext zero)
        · right; apply Fin.ext; have := id.isLt; change id.val = 1; omega
      rcases casesId with rfl | rfl
      · change k.length = 32 at pk
        change s.length = 64 at sig
        simp [provider, schnorr, direct, curveArg, usual, Order.call, Operand.get, pk, sig, msg,
          guard, host.secp k s m pk sig msg]
      · change k.length = 66 at pk
        change s.length = 132 at sig
        obtain ⟨c, opened, tag, width⟩ := exists_prepared host.namedOpen
        have verdict := host.p521 c k s m opened pk sig msg
        change schnorr b (some (curveArg (.named 1))) true k s m = _
        have idEq : (curveArg (.named 1)).id = 1 := rfl
        simp [schnorr, idEq, direct, usual, Order.call, Operand.get, check, checked, tag, width,
          opened, pk, sig, msg, guard, Int.not_lt.mpr verdict.1, verdict.2]
    | explicit w fields =>
      change k.length = w at pk
      change s.length = 2*w at sig
      obtain ⟨pos, bound, len, valid⟩ := live
      have small : w.toUInt8.toNat = w := UInt8.toNat_ofNat_of_lt' (by change w < 256; omega)
      have lead : fields.head? ≠ some 0 := by
        intro eq
        obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp eq
        rw [CCrypto.zeroLeadingField_rejected] at valid
        contradiction
      have preparation := host.explicitOpen w.toUInt8 fields (by rw [small]; omega)
        (by rwa [small]) (by rwa [small]) lead
      simp only [small, valid, if_true] at preparation
      obtain ⟨c, opened, tag, width⟩ := exists_prepared preparation
      have verified := explicit_verifies b ctx w fields c opened (Prod.ext tag width)
        (fun k s m => host.equation w fields c k s m ⟨pos, bound, len, valid⟩ opened)
      exact verified k s m pk sig msg

/-- Run the two C handlers at their VM operand and workspace boundaries.
The descriptor returned by LOADCURVE supplies the next callback's raw
curve argument. Both instruction dispatch charges are included. -/
def loadThenCheck (b : Backend H) (f : ExecFrame) (dst : Nat) (w : UInt8) (fields : Bytes)
    (key sig msg : UInt8) (st : Machine) : Option Machine := do
  let beforeLoad ← st.debit 1
  let (loaded, arg) ← Curves.load (provider b) w fields beforeLoad
  let beforeCheck ← loaded.debit 1
  Curves.schnorr (provider b) arg f dst key sig msg beforeCheck

/-- Replacing a decoded LOADCURVE and BIP340SCHNORR prefix with the source
handlers preserves the complete machine passed to any RegScript suffix.
The only cryptographic hypotheses are on setup and the backend verdicts. -/
theorem loadThenCheck_eq (b : Backend H) (ctx : Context) (math : Arithmetic b ctx)
    (f : ExecFrame) (loadOffset checkOffset : Nat) (header w : UInt8) (fields : Bytes)
    (key sig msg : UInt8) (tail : List Wire.Instr) (st : Machine) (family : header.toNat / 16 = 11) :
    (loadThenCheck b f (header.toNat % 16) w fields key sig msg st).bind (execCode ctx f tail) =
      execCode ctx f (.op loadOffset 0xb0 (0x23 :: w :: fields) ::
        .op checkOffset header [0x24, key, sig, msg] :: tail) st := by
  have faithful := implements b ctx math
  simp only [execCode, execInstr, family, ↓reduceIte, loadThenCheck]
  cases first : st.debit 1 with
  | none => rfl
  | some paid =>
    change (((Curves.load (provider b) w fields paid).bind _).bind _) =
      ((loadDomain paid (w :: fields)).bind _)
    rw [Curves.load_eq _ ctx faithful]
    cases h : loadDomain paid (w :: fields) with
    | none => rfl
    | some loaded =>
      have domain := Curves.loadDomain_reachable h
      simp only [Option.map_some, Option.bind_some, bind]
      cases second : loaded.debit 1 with
      | none => rfl
      | some before =>
        have same : before.curve = loaded.curve := by
          unfold Machine.debit at second
          split at second <;> cases second
          rfl
        have live : Curves.Reachable before.curve := same ▸ domain
        simp only [Option.bind_some]
        rw [← same, Curves.schnorr_eq _ ctx f checkOffset _ _ _ _ before (faithful.verifies live)]

end RegScript.CSource.NativeCurves
