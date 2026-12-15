import RegScript.CSourceFrontend
import RegScript.CCurveOps

namespace RegScript.CSource.Curves
open VM

/-- The C callback observes an integer tag, the field width and the borrowed
descriptor bytes. Named domains have an empty descriptor. -/
structure CurveArg where
  id : Int
  width : Nat
  descriptor : Bytes
  deriving DecidableEq

def curveArg : Domain → CurveArg
  | .named id => ⟨id.val, if id.val = 0 then 32 else 66, []⟩
  | .explicit w fields => ⟨-1, w, w.toUInt8 :: fields⟩

/-- The native signature callback's outer result reports completion. A
completed invalid signature supplies some false. Neither service may
mutate the VM or the borrowed inputs outside its designated output. -/
structure Provider where
  domain : Bytes → Bool
  schnorr : CurveArg → Bytes → Bytes → Bytes → Option Bool

def Reachable : Domain → Prop
  | .named _ => True
  | .explicit w fields => 0 < w ∧ w ≤ 66 ∧ fields.length = 6*w ∧ validDomain w fields = true

/-- Only calls that the C handlers can reach require agreement. The host
completes signature checks on malformed keys and signatures of the right
length too, returning the mathematical verdict. -/
structure Implements (p : Provider) (ctx : Context) : Prop where
  domain : ∀ (w : UInt8) fields, w.toNat ≠ 0 → w.toNat ≤ 66 → fields.length = 6*w.toNat →
    fields.head? ≠ some 0 → p.domain (w :: fields) = validDomain w.toNat fields
  schnorr : ∀ d pk sig msg, Reachable d →
    pk.length = (schnorrParams d).1 → sig.length = 2 * (schnorrParams d).1 → msg.length = 32 →
    p.schnorr (curveArg d) pk sig msg = some (ctx.schnorr d pk sig msg)

/-- Only the curve installed at this instruction can reach the signature
callback. The descriptor validation contract is consumed by LOADCURVE. -/
def Verifies (p : Provider) (ctx : Context) (d : Domain) : Prop :=
  ∀ pk sig msg, pk.length = (schnorrParams d).1 →
    sig.length = 2 * (schnorrParams d).1 → msg.length = 32 →
    p.schnorr (curveArg d) pk sig msg = some (ctx.schnorr d pk sig msg)

theorem Implements.verifies {p : Provider} {ctx : Context} (h : Implements p ctx)
    {d : Domain} (live : Reachable d) : Verifies p ctx d :=
  fun pk sig msg => h.schnorr d pk sig msg live

private inductive Operand where | key | signature | message

private def Operand.name : Operand → String
  | .key => "pk" | .signature => "sig" | .message => "msg"

private def Operand.get (k s m : Bytes) : Operand → Bytes
  | .key => k | .signature => s | .message => m

private structure Verify where
  signatureFactor : Nat
  messageWidth : Nat
  limbWidth : Nat
  factor : Nat
  bias : Nat
  fixedLimbWidth : Nat
  fixedBase : Nat
  fixedWidthFactor : Nat
  fixedLimbFactor : Nat
  secpPrice : Nat
  p521Price : Nat
  first : Operand
  second : Operand
  third : Operand

private def Verify.lines (v : Verify) : List String := [
  "static _Bool schnorr(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan pk, sig, msg;",
  "    _Bool valid;", "    if (!rs_operand(m, r, &pk) || !rs_operand(m, r, &sig) || !rs_operand(m, r, &msg))",
  "        return 0;", "    size_t w = m->curve.width;",
  s!"    if (pk.len != w || sig.len != {v.signatureFactor} * w || msg.len != {v.messageWidth})", "        return 0;",
  s!"    size_t limbs = units(w, {v.limbWidth});", s!"    size_t price = ({v.factor} * w + {v.bias}) * limbs * limbs;",
  s!"    size_t fixed_limbs = units(w, {v.fixedLimbWidth});",
  s!"    size_t measured = {v.fixedBase} + w * ({v.fixedWidthFactor} + {v.fixedLimbFactor} * fixed_limbs * fixed_limbs);",
  "    if (price < measured)", "        price = measured;",
  "    if (m->curve.id == 0)", s!"        price = {v.secpPrice};",
  "    if (m->curve.id == 1)", s!"        price = {v.p521Price};",
  "    return debit(m, price) && m->v->schnorr && m->v->schnorr(m->v->user, &m->curve, " ++
   v.first.name ++ ", " ++ v.second.name ++ ", " ++ v.third.name ++ ", &valid) && put_bool(m, dst, valid);", "}"]

private def verify : { v : Verify // cHandlerLines! "policy.c" "schnorr" = v.lines } :=
  ⟨⟨2, 32, 8, 10, 4, 4, 199, 50, 4, 199, 2999, .key, .signature, .message⟩, by decide +kernel⟩

private def Verify.price (v : Verify) (arg : CurveArg) : Nat :=
  let limbs := (arg.width + (v.limbWidth - 1)) / v.limbWidth
  if arg.id = 1 then v.p521Price else if arg.id = 0 then v.secpPrice
  else
    let fixedLimbs := (arg.width + (v.fixedLimbWidth - 1)) / v.fixedLimbWidth
    max ((v.factor * arg.width + v.bias) * limbs * limbs)
      (v.fixedBase + arg.width * (v.fixedWidthFactor + v.fixedLimbFactor * fixedLimbs * fixedLimbs))

private theorem named_ids (id : Fin 2) : id = 0 ∨ id = 1 := by
  by_cases h : id.val = 0
  · exact .inl (Fin.ext h)
  · right; apply Fin.ext; have := id.isLt; change id.val = 1; omega

private theorem params (d : Domain) :
    ((curveArg d).width, verify.val.price (curveArg d)) = schnorrParams d := by
  cases d with
  | named id =>
    rcases named_ids id with rfl | rfl <;> rfl
  | explicit w fields => simp [curveArg, verify, Verify.price, schnorrParams, units, Nat.pow_two, Nat.mul_assoc]

/-- The imported handler checks operand sizes and computes the price before
passing its deferred provider call to the debit-and-write continuation. -/
def schnorrInputs (p : Provider) (arg : CurveArg) (pk sig msg : Bytes)
    (finish : Nat → (Unit → Option Bool) → Option α) : Option α := do
  let v := verify.val
  guard (pk.length == arg.width && sig.length == v.signatureFactor * arg.width && msg.length == v.messageWidth)
  finish (v.price arg) (fun _ => p.schnorr arg
    (v.first.get pk sig msg) (v.second.get pk sig msg) (v.third.get pk sig msg))

theorem schnorrInputs_eq (p : Provider) (d : Domain) (pk sig msg : Bytes)
    (finish : Nat → (Unit → Option Bool) → Option α) :
    schnorrInputs p (curveArg d) pk sig msg finish = (do
      let (w, price) := schnorrParams d
      guard (pk.length = w ∧ sig.length = 2*w ∧ msg.length = 32)
      finish price (fun _ => p.schnorr (curveArg d) pk sig msg)) := by
  rw [← params d]
  unfold schnorrInputs
  simp only [Bool.and_eq_true, beq_iff_eq, guard]
  change (do
    (if (pk.length = (curveArg d).width ∧ sig.length = 2*(curveArg d).width) ∧ msg.length = 32
      then pure () else failure)
    finish _ _) = _
  simp only [and_assoc]
  rfl

theorem schnorrInputs_map (p : Provider) (arg : CurveArg) (pk sig msg : Bytes)
    (finish : Nat → (Unit → Option Bool) → Option α)
    (after : Nat → (Unit → Option Bool) → Option β) (observe : α → β)
    (eq : ∀ cost verdict, (finish cost verdict).map observe = after cost verdict) :
    (schnorrInputs p arg pk sig msg finish).map observe =
      schnorrInputs p arg pk sig msg after := by
  unfold schnorrInputs
  by_cases ok : (pk.length == arg.width && sig.length == verify.val.signatureFactor * arg.width &&
    msg.length == verify.val.messageWidth) = true <;> simp [guard, ok, eq, failure]

/-- The C Schnorr handler at its operand, debit and destination helper
boundaries. Their effects are supplied by the logical VM operations. A
missing callback or operational error gives none, before the result write. -/
def schnorr (p : Provider) (arg : CurveArg) (f : ExecFrame) (dst : Nat) (a b c : UInt8) (st : Machine) : Option Machine := do
  let pk ← st.source f.ordinals.head? a
  let sig ← st.source f.ordinals.head? b
  let msg ← st.source f.ordinals.head? c
  schnorrInputs p arg pk sig msg fun cost verdict => do
    let paid ← st.debit cost
    let valid ← verdict ()
    paid.write dst (boolValue valid)

theorem schnorr_eq (p : Provider) (ctx : Context) (f : ExecFrame)
    (offset dst : Nat) (a b c : UInt8) (st : Machine) (host : Verifies p ctx st.curve) :
    schnorr p (curveArg st.curve) f dst a b c st = policy ctx f offset dst [0x24, a, b, c] st := by
  rw [CCrypto.schnorr_correct]
  unfold schnorr schnorrInputs
  have w := congrArg Prod.fst (params st.curve)
  have cost := congrArg Prod.snd (params st.curve)
  dsimp only at w cost
  cases ha : st.source f.ordinals.head? a with
  | none => rfl
  | some pk =>
    cases hb : st.source f.ordinals.head? b with
    | none => rfl
    | some sig =>
      cases hc : st.source f.ordinals.head? c with
      | none => rfl
      | some msg =>
        simp only [bind, Option.bind_some, w, cost]
        change (Option.bind (guard (pk.length == _ && sig.length == 2 * _ && msg.length == 32)) _) = _
        by_cases sizes : pk.length = (schnorrParams st.curve).1 ∧
            sig.length = 2 * (schnorrParams st.curve).1 ∧ msg.length = 32
        · obtain ⟨hk, hs, hm⟩ := sizes
          simp [hk, hs, hm, guard, host pk sig msg hk hs hm, verify, Operand.get, Option.bind]
        · simp [guard, Bool.and_eq_true, sizes, and_assoc, failure, verify, Operand.get]

structure Load where
  maxId : Nat
  secpWidth : Nat
  p521Width : Nat
  maxWidth : Nat
  fields : Nat
  fieldFactor : Nat

private def Load.lines (v : Load) : List String := [
  "static _Bool load_curve(Machine *m, Reader *r) {", "    size_t start = r->pos;", "    uint8_t width;",
  "    if (!rs_byte(r, &width))", "        return 0;", "    if (width == 0) {", "        uint64_t id;",
  s!"        if (!rs_compact(r, &id) || id > {v.maxId})", "            return 0;",
  "        m->curve = (RsCurve){.id = (int)id, .width = id == 0 ? " ++ toString v.secpWidth ++
    "U : " ++ toString v.p521Width ++ "U};", "        return 1;", "    }", "    RsSpan fields;",
  s!"    if (width > {v.maxWidth} || !rs_take(r, {v.fields}U * width, &fields) || fields.data[0] == 0)",
  "        return 0;", "    RsSpan descriptor = {r->bytes.data + start, 1 + fields.len};",
  "    size_t limbs = units(width, 8);",
  s!"    if (!debit(m, units(descriptor.len, 8) + {v.fieldFactor} * limbs * limbs))", "        return 0;",
  "    if (!m->v->domain || !m->v->domain(m->v->user, descriptor))", "        return 0;",
  "    m->curve = (RsCurve){.id = -1, .width = width, .descriptor = descriptor};", "    return 1;", "}"]

def loading : { v : Load // cHandlerLines! "policy.c" "load_curve" = v.lines } :=
  ⟨⟨1, 32, 66, 66, 6, 4⟩, by decide +kernel⟩

/-- Run LOADCURVE on the scanner's framed operand bytes. The matched frame
ends after the named identifier or the six fixed-width fields. -/
def load (p : Provider) (w : UInt8) (fields : Bytes) (st : Machine) : Option (Machine × CurveArg) := do
  let b := loading.val
  if w.toNat = 0 then
    let (id, []) ← readCompact fields | none
    if h : id ≤ b.maxId then
      let arg : CurveArg := ⟨id, if id = 0 then b.secpWidth else b.p521Width, []⟩
      return ({st with curve := .named ⟨id, by change id ≤ 1 at h; omega⟩}, arg)
    else none
  else
    guard (w.toNat ≤ b.maxWidth && fields.length == b.fields * w.toNat)
    guard (fields.head? != some 0)
    let paid ← st.debit (units (1 + fields.length) + b.fieldFactor * units w.toNat * units w.toNat)
    guard (p.domain (w :: fields))
    return ({paid with curve := .explicit w.toNat fields}, ⟨-1, w.toNat, w :: fields⟩)

theorem load_eq (p : Provider) (ctx : Context) (host : Implements p ctx)
    (w : UInt8) (fields : Bytes) (st : Machine) :
    load p w fields st = (loadDomain st (w :: fields)).map (fun m => (m, curveArg m.curve)) := by
  unfold load loadDomain
  by_cases zero : w.toNat = 0
  · simp only [zero, ↓reduceIte]
    cases h : readCompact fields with
    | none => rfl
    | some pair =>
      obtain ⟨id, tail⟩ := pair
      cases tail with
      | cons => rfl
      | nil =>
        by_cases ok : id < 2
        · have hi : id ≤ 1 := by omega
          simp [ok, pure, bind, Option.bind, curveArg, loading, hi]
        · have hi : ¬ id ≤ loading.val.maxId := by change ¬ id ≤ 1; omega
          simp [hi, ok, bind, Option.bind]
  · simp only [zero, ↓reduceIte]
    by_cases shape : w.toNat ≤ 66 ∧ fields.length = 6 * w.toNat
    · obtain ⟨bound, len⟩ := shape
      by_cases leading : fields.head? = some 0
      · obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp leading
        simp [loading, bound, len, guard, failure, CCrypto.zeroLeadingField_rejected]
      · rw [host.domain _ _ zero bound len leading]
        simp [loading, bound, len, guard, leading, Nat.pow_two, Nat.mul_assoc]
        cases st.debit _ <;> cases validDomain w.toNat fields <;> simp [curveArg, failure]
    · by_cases bound : w.toNat ≤ 66
      · have len : fields.length ≠ 6 * w.toNat := fun eq => shape ⟨bound, eq⟩
        simp [loading, bound, len, guard, failure]
      · simp [loading, bound, guard, failure]

theorem reachable_default : Reachable (({} : Machine).curve) := trivial

theorem loadDomain_reachable {st next : Machine} {bytes : Bytes}
    (loaded : loadDomain st bytes = some next) : Reachable next.curve := by
  cases bytes with
  | nil => contradiction
  | cons w fields =>
    by_cases zero : w.toNat = 0
    · simp only [loadDomain, zero, ↓reduceIte] at loaded
      cases parsed : readCompact fields with
      | none => simp [parsed] at loaded
      | some pair =>
        obtain ⟨id, tail⟩ := pair
        cases tail with
        | cons => simp [parsed] at loaded
        | nil =>
          by_cases known : id < 2 <;> simp [parsed, known] at loaded
          subst next
          trivial
    · by_cases shape : w.toNat ≤ 66 ∧ fields.length = 6 * w.toNat
      · obtain ⟨bound, len⟩ := shape
        cases debit : st.debit (units (1 + 6*w.toNat) + 4*(units w.toNat)^2) with
        | none => simp [loadDomain, zero, bound, len, debit, guard] at loaded
        | some paid =>
          by_cases valid : validDomain w.toNat fields = true <;>
            simp [loadDomain, zero, bound, len, debit, valid, guard, failure, Alternative.failure] at loaded
          subst next
          exact ⟨Nat.pos_of_ne_zero zero, bound, len, valid⟩
      · have bad : (decide (w.toNat ≤ 66) && (fields.length == 6*w.toNat)) = false := by
          simpa [Bool.and_eq_true] using shape
        simp [loadDomain, zero, bad, guard, failure, Alternative.failure] at loaded

/-- A descriptor installed by this C handler meets the next SCHNORR call's
domain premise, including its physical tag, width and borrowed bytes. -/
theorem loaded_curve (p : Provider) (ctx : Context) (host : Implements p ctx)
    {st next : Machine} {w : UInt8} {fields : Bytes} {arg : CurveArg}
    (accepted : load p w fields st = some (next, arg)) :
    Reachable next.curve ∧ arg = curveArg next.curve := by
  rw [load_eq p ctx host] at accepted
  cases found : loadDomain st (w :: fields) with
  | none => simp [found] at accepted
  | some m =>
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    exact ⟨loadDomain_reachable found, rfl⟩

/-- A reference provider witnesses consistency of the contract for any Lean
crypto context, without opening or linking a cryptographic library. -/
def reference (ctx : Context) : Provider where
  domain
    | w :: fields => validDomain w.toNat fields
    | [] => false
  schnorr arg pk sig msg := do
    let d ← if arg.id = -1 then
        match arg.descriptor with
        | _ :: fields => some (Domain.explicit arg.width fields)
        | [] => none
      else if arg.id = 0 then some (.named 0)
      else if arg.id = 1 then some (.named 1) else none
    return ctx.schnorr d pk sig msg

theorem reference_implements (ctx : Context) : Implements (reference ctx) ctx := by
  constructor
  · intros; rfl
  · intro d pk sig msg _ _ _ _
    cases d with
    | named id =>
      rcases named_ids id with rfl | rfl <;> rfl
    | explicit => rfl

end RegScript.CSource.Curves
