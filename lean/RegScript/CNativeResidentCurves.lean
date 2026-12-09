import RegScript.CSourceScanHeader
import RegScript.CNativeCurveAdapter
import RegScript.CSourceOperandSchnorr

namespace RegScript.CSource.NativeResidentCurves
open VM CellWrite NativeCurves

/-- Native backend selection, three resident input borrows, physical debit
and destination write agree with the policy at the public provider boundary. -/
theorem schnorr_eq (b : Backend H) (ctx : Context) (math : Arithmetic b ctx)
    (fetch : Operand.Fetch σ) (stores : Providers σ) (d : Decoder σ) (sized : Operand.Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (resident : Dest.Resident l q.memory) (w : Charge.Work) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (vm : Machine) (domain : Curves.Reachable vm.curve) (frame : ExecFrame) (ord : Option UInt8)
    (loop : frame.ordinals.head? = ord.map UInt8.toNat) (offset dst : Nat)
    (program : Bytes) (r : Reader) {sizeMax : Nat} (live : r.Live program sizeMax)
    (a c m : UInt8) (tail : Bytes) (wire : r.unread program = a :: c :: m :: tail) :
    (ResidentSchnorr.call fetch stores (provider b) l q (Curves.curveArg vm.curve) ord w dst program r).map
      (fun (next, paid, after) => (next.unread program, ResidentSchnorr.machine d l after paid vm)) =
      (policy ctx frame offset dst [0x24,a,c,m] (ResidentSchnorr.machine d l q w vm)).map
        (fun next => (tail, next)) :=
  ResidentSchnorr.policy_eq fetch stores (provider b) ctx d sized l q free owns
    resident w budget vm ((implements b ctx math).verifies domain) frame ord loop offset dst program r live a c m tail wire

/-- The load_curve start pointer precedes the width, so the native domain
callback receives the original descriptor slice from the program. -/
def load (b : Backend H) (program : Bytes) (r : Reader) (w : Charge.Work) :
    Option (Reader × Charge.Work × Curves.CurveArg) := do
  let body := Curves.loading.val
  let (width, fieldsAt) ← r.byte? program
  if width = 0 then
    let (id, next) ← PolicyRead.compact? program fieldsAt
    guard (id ≤ body.maxId)
    return (next, w, ⟨id, if id = 0 then body.secpWidth else body.p521Width, []⟩)
  guard (width.toNat ≤ body.maxWidth)
  let (fields, next) ← PolicyRead.payload fieldsAt program (body.fields * width.toNat)
  guard (fields.head? != some 0)
  let desc := (program.drop ((r.data.map (· + r.pos)).getD 0)).take (1 + fields.length)
  let limbs := units width.toNat
  let (true, paid) ← Charge.debit (units desc.length + body.fieldFactor * limbs * limbs) w | none
  guard ((provider b).domain desc)
  return (next, paid, ⟨-1, width.toNat, desc⟩)

def cost (width : UInt8) := units (1 + 6 * width.toNat) + 4 * (units width.toNat)^2

/-- For every small descriptor the exact C byte cursor, charge and loaded
domain follow from the scalar kernel, with no backend assumptions. -/
theorem load_word (b : Backend H) (program : Bytes) (r : Reader) (w : Charge.Work)
    {sizeMax : Nat} (live : r.Live program sizeMax) (width : UInt8) (fields tail : Bytes)
    (pos : 0 < width.toNat) (small : width.toNat ≤ 4) (len : fields.length = 6*width.toNat)
    (wire : r.unread program = (width :: fields) ++ tail) :
    load b program r w = (do
      let (true, paid) ← Charge.debit (cost width) w | none
      guard (validDomain width.toNat fields)
      return ((r.skip 1).skip fields.length, paid, Curves.curveArg (.explicit width.toNat fields))) := by
  have total := Reader.unread_length live
  rw [wire] at total
  have room : 1 + fields.length ≤ r.len - r.pos := by simp at total; omega
  have nextLive := Reader.skip_live live (n := 1) (by omega)
  have nextWire : (r.skip 1).unread program = fields ++ tail := by
    rw [Reader.unread_skip, wire]; rfl
  have desc := Reader.borrowed_bytes (n := 1 + fields.length) live room
  rw [wire, show 1 + fields.length = (width :: fields).length by simp; omega, List.take_left] at desc
  have nz : width ≠ 0 := by intro eq; subst width; contradiction
  have bound : width.toNat ≤ 66 := by omega
  have took := PolicyRead.payload_step nextLive (6*width.toNat)
  rw [nextWire, ← len] at took
  simp only [List.length_append, Nat.le_add_right, if_true, List.take_left] at took
  simp only [load, PolicyRead.byte_step live, wire, List.cons_append, List.head?_cons, Option.map_some,
    bind, Option.bind_some, nz, ↓reduceIte, Curves.loading, bound, guard, pure, ← len, took]
  simp only [List.length_cons, Nat.add_comm _ 1] at desc
  rw [desc]
  change (do
    let _ ← (guard (fields.head? != some 0) : Option Unit)
    let (true, paid) ← Charge.debit (units (width :: fields).length + 4 * units width.toNat * units width.toNat) w | none
    let _ ← (guard (NativeCurves.domain b (some (width :: fields))) : Option Unit)
    return ((r.skip 1).skip fields.length, paid, _)) = _
  rw [domain_word b width fields pos small]
  simp only [len, beq_self_eq_true, Bool.true_and, List.length_cons,
    Nat.add_comm (6 * width.toNat) 1, cost, Nat.pow_two, ← Nat.mul_assoc]
  by_cases lead : fields.head? = some 0
  · obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.mp lead
    simp [CCrypto.zeroLeadingField_rejected, guard, failure]
    cases Charge.debit _ w with
    | none => rfl
    | some pair => cases pair with | mk ok _ => cases ok <;> rfl
  · simp [lead, guard, Curves.curveArg]

private inductive Arm where | load | schnorr
  deriving DecidableEq

private def Arm.stmt : Arm → String
  | .load => "        return load_curve(m, r);"
  | .schnorr => "        return schnorr(m, r, dst);"

/-- Clang's switch jumps to the selected label. Only local declarations
precede the switch on kind. -/
private def arms := cHandlerLines! "policy.c" "rs_policy_op"

private structure Routes where
  first : Arm
  second : Arm
  entry : arms.take 5 = ["_Bool rs_policy_op(Machine *m, Reader *r, unsigned int kind, unsigned int dst) {",
    "    RsSpan a, b;", "    uint64_t n;", "    _Bool value;", "    switch (kind) {"]
  exits : (arms.reverse.take 8).reverse = ["      case P_LOADCURVE:", first.stmt, "      case P_BIP340SCHNORR:", second.stmt,
    "      default:", "        return 0;", "    }", "}"]

private def routes : Routes := ⟨.load, .schnorr, by decide +kernel, by decide +kernel⟩

private def arm (kind : UInt8) : Option Arm :=
  if kind.toNat = cEnumValue! "P_LOADCURVE" then some routes.first
  else if kind.toNat = cEnumValue! "P_BIP340SCHNORR" then some routes.second else none

private def beginPolicy (target : Arm) (program : Bytes) (r : Reader) (w : Charge.Work) :
    Option (Reader × Charge.Work × Nat) := do
  let (header, atKind) ← Reader.byte? program r
  let dst ← ScanHeader.policyDest? header
  let (true, paid) ← Charge.debit ScanHeader.dispatchCost w | none
  let (kind, args) ← Reader.byte? program atKind
  guard (!(dst != 0 && requiresZero kind))
  guard (arm kind = some target)
  return (args, paid, dst)

private theorem begin_eq (target : Arm) (program : Bytes) (r : Reader) (w : Charge.Work) {max : Nat}
    (live : r.Live program max) (header kind : UInt8) (tail : Bytes)
    (bytes : r.unread program = header :: kind :: tail)
    (pol : header.toNat / 16 = 11) (selected : arm kind = some target)
    (dest : (header.toNat % 16 != 0 && requiresZero kind) = false) :
    beginPolicy target program r w = (do
      let (true, paid) ← Charge.debit 1 w | none
      return (r.skip 2, paid, header.toNat % 16)) := by
  have room : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length live, bytes]; simp
  have next := Reader.skip_live live room
  have after : (r.skip 1).unread program = kind :: tail := by rw [Reader.unread_skip, bytes]; rfl
  have bump : (r.skip 1).skip 1 = r.skip 2 := by simp [Reader.skip, Nat.add_assoc]
  have charge : ScanHeader.dispatchCost = 1 := rfl
  simp only [beginPolicy, PolicyRead.byte_step live, bytes, List.head?_cons, Option.map_some, bind,
    Option.bind_some, ScanHeader.policyDest_eq header pol, charge]
  cases Charge.debit 1 w with
  | none => rfl
  | some pair =>
    obtain ⟨ok, paid⟩ := pair
    have okDest : header.toNat % 16 = 0 ∨ requiresZero kind = false := by
      by_cases zero : header.toNat % 16 = 0
      · exact .inl zero
      · right; simpa [zero] using dest
    cases ok <;> simp [PolicyRead.byte_step next, after, selected, okDest, bump, guard]

/-- Execute the two consecutive policy headers and pass the installed
descriptor and remaining work into the signature handler. -/
def pair (b : Backend H) (fetch : Operand.Fetch σ) (stores : Providers σ) (l : Layout)
    (q : Dest.State σ) (ord : Option UInt8) (program : Bytes) (r : Reader) (w : Charge.Work) :
    Option (Reader × Charge.Work × Dest.State σ × Curves.CurveArg) := do
  let (args, first, _) ← beginPolicy .load program r w
  let (next, loaded, arg) ← load b program args first
  let (selectors, second, dst) ← beginPolicy .schnorr program next loaded
  let (endCode, paid, after) ← ResidentSchnorr.call fetch stores (provider b) l q arg ord second dst program selectors
  return (endCode, paid, after, arg)

private def funded (w : Charge.Work) (n : Nat) : Option Charge.Work := do
  let (true, p) ← Charge.debit n w | none
  return p

private theorem through_debit (w : Charge.Work) (n : Nat) (k : Charge.Work → Option α) :
    (do let (true, p) ← Charge.debit n w | none
        k p) = (funded w n).bind k := by
  cases h : Charge.debit n w with
  | none => simp [funded, h]
  | some pair =>
    obtain ⟨ok, paid⟩ := pair
    cases ok <;> simp [funded, h]

private theorem pay_eq (w : Charge.Work) (n : Nat)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) (d : Decoder σ) (l : Layout) (q : Dest.State σ)
    (vm : Machine) :
    match funded w n with
    | none => (ResidentSchnorr.machine d l q w vm).debit n = none
    | some paid => (ResidentSchnorr.machine d l q w vm).debit n =
          some (ResidentSchnorr.machine d l q paid vm) ∧
        paid.spent.toNat + paid.remaining.toNat < 2^32 := by
  by_cases enough : n ≤ w.remaining.toNat
  · obtain ⟨paid, got, spent, remaining⟩ := Charge.debit_accounting w n budget enough
    simp only [funded, got, bind, Option.bind_some, pure]
    constructor
    · simp [ResidentSchnorr.machine, Native.Store.view, Machine.debit, enough, remaining]
    · omega
  · simp [funded, Charge.debit_eq, Nat.lt_of_not_ge enough, ResidentSchnorr.machine,
      Native.Store.view, Machine.debit, enough]

/-- Project the curve from the descriptor tagged by the C machine. -/
def installed (arg : Curves.CurveArg) : Domain :=
  if arg.id = 0 then .named 0 else if arg.id = 1 then .named 1
  else .explicit arg.width arg.descriptor.tail

/-- Observe the unread program, physical cells, work, and installed curve. -/
def observe (d : Decoder σ) (l : Layout) (vm : Machine) (program : Bytes)
    (out : Reader × Charge.Work × Dest.State σ × Curves.CurveArg) : Bytes × Machine :=
  (out.1.unread program, ResidentSchnorr.machine d l out.2.2.1 out.2.1 {vm with curve := installed out.2.2.2})

/-- Two actual policy headers share one raw reader, descriptor and work
account. The observation includes the full VM state and the unread suffix. -/
theorem pair_word_eq (b : Backend H) (ctx : Context)
    (fetch : Operand.Fetch σ) (stores : Providers σ) (d : Decoder σ) (sized : Operand.Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (resident : Dest.Resident l q.memory) (w : Charge.Work) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (vm : Machine) (frame : ExecFrame) (ord : Option UInt8) (loop : frame.ordinals.head? = ord.map UInt8.toNat)
    (program : Bytes) (r : Reader) {max : Nat} (live : r.Live program max)
    (header width a c m : UInt8) (fields tail : Bytes) (loadOffset checkOffset : Nat)
    (pos : 0 < width.toNat) (small : width.toNat ≤ 4) (len : fields.length = 6*width.toNat)
    (family : header.toNat / 16 = 11)
    (backend : validDomain width.toNat fields = true →
      ∃ prepared, b.openCurve (some (Curves.curveArg (.explicit width.toNat fields))) = some prepared ∧
        prepared.geometry = (-1, width.toNat) ∧
        ∀ pk sig msg : Bytes, pk.length = width.toNat → sig.length = 2*width.toNat → msg.length = 32 →
          Verdict (b.equation prepared.field width.toNat pk sig msg)
            (ctx.schnorr (.explicit width.toNat fields) pk sig msg))
    (wire : r.unread program = [0xb0,0x23,width] ++ fields ++ [header,0x24,a,c,m] ++ tail) :
    (pair b fetch stores l q ord program r w).map (observe d l vm program) =
      ((execInstr ctx frame (.op loadOffset 0xb0 (0x23 :: width :: fields)) (ResidentSchnorr.machine d l q w vm)).bind
        (execInstr ctx frame (.op checkOffset header [0x24,a,c,m]))).map (fun next => (tail,next)) := by
  let args := r.skip 2
  let after := (args.skip 1).skip fields.length
  let suffix := header :: 0x24 :: a :: c :: m :: tail
  have raw : r.unread program = 0xb0 :: 0x23 :: (width :: fields) ++ suffix := by
    simpa [suffix, List.append_assoc] using wire
  have n0 : 2 ≤ r.len - r.pos := by rw [← Reader.unread_length live, raw]; simp
  have liveA : args.Live program max := Reader.skip_live live n0
  have rawA : args.unread program = (width :: fields) ++ suffix := by rw [Reader.unread_skip, raw]; rfl
  have n1 : 1 + fields.length ≤ args.len - args.pos := by rw [← Reader.unread_length liveA, rawA]; simp; omega
  have liveB : after.Live program max := by
    have single : 1 ≤ args.len - args.pos := by omega
    apply Reader.skip_live (Reader.skip_live liveA single)
    change fields.length ≤ args.len - (args.pos + 1)
    omega
  have rawB : after.unread program = suffix := by
    simp only [after, Reader.unread_skip, rawA, List.cons_append, List.drop_succ_cons, List.drop_zero, List.drop_left]
  have n2 : 2 ≤ after.len - after.pos := by rw [← Reader.unread_length liveB, rawB]; simp [suffix]
  have liveC := Reader.skip_live liveB n2
  have rawC : (after.skip 2).unread program = a :: c :: m :: tail := by rw [Reader.unread_skip, rawB]; rfl
  have h0 := begin_eq .load program r w live 0xb0 0x23 _ raw rfl (by decide +kernel) (by decide +kernel)
  rw [through_debit] at h0
  have h1 (work : Charge.Work) := load_word b program args work liveA width fields suffix pos small len rawA
  have freely : requiresZero 0x24 = false := by decide +kernel
  have h2 (work : Charge.Work) := begin_eq .schnorr program after work liveB header 0x24 _ rawB family
    (by decide +kernel) (by simp [freely])
  have bound : width.toNat ≤ 66 := by omega
  have nz : width.toNat ≠ 0 := by omega
  let selected : Domain := .explicit width.toNat fields
  let baseVM := {vm with curve := selected}
  have spec (st : Machine) :
      policy ctx frame loadOffset 0 (0x23 :: width :: fields) st = (do
        let paid ← st.debit (cost width)
        guard (validDomain width.toNat fields)
        return {paid with curve := selected}) := by
    simp [policy, loadDomain, cost, nz, len, bound, selected, guard]
  simp only [execInstr, family, ↓reduceIte]
  change _ = (((((ResidentSchnorr.machine d l q w vm).debit 1).bind
    (policy ctx frame loadOffset 0 (0x23 :: width :: fields))).bind fun s =>
      (s.debit 1).bind (policy ctx frame checkOffset (header.toNat % 16) [0x24,a,c,m])).map _)
  unfold pair
  rw [h0]
  have pay0 := pay_eq w 1 budget d l q vm
  cases first : funded w 1 with
  | none => rw [first] at pay0; simp [pay0]
  | some firstW =>
    rw [first] at pay0
    simp only [Option.bind_some, pay0.1, bind, pure]
    have loaded := h1 firstW
    rw [through_debit] at loaded
    change _ = (((policy ctx frame loadOffset 0 (0x23 :: width :: fields)
      (ResidentSchnorr.machine d l q firstW vm)).bind _).map _)
    rw [spec]
    change _ = (((((ResidentSchnorr.machine d l q firstW vm).debit (cost width)).bind _).bind _).map _)
    change (((load b program args firstW).bind _).map _) = _
    rw [loaded]
    have pay1 := pay_eq firstW (cost width) pay0.2 d l q vm
    cases charged : funded firstW (cost width) with
    | none => rw [charged] at pay1; simp [pay1]
    | some loadW =>
      rw [charged] at pay1
      simp only [pay1.1, Option.bind_some]
      cases domain : validDomain width.toNat fields with
      | false => rfl
      | true =>
        obtain ⟨prepared, opened, geometry, equation⟩ := backend domain
        have verifies := explicit_verifies b ctx width.toNat fields prepared opened geometry equation
        have checking := h2 loadW
        rw [through_debit] at checking
        simp only [guard, if_true, pure, bind, Option.bind_some]
        change (((beginPolicy .schnorr program after loadW).bind _).map _) = _
        rw [checking]
        have pay2 := pay_eq loadW 1 pay1.2 d l q baseVM
        cases second : funded loadW 1 with
        | none =>
          rw [second] at pay2
          change _ = (((ResidentSchnorr.machine d l q loadW baseVM).debit 1).bind _ |>.map _)
          simp [pay2]
        | some checkW =>
          rw [second] at pay2
          change _ = (((ResidentSchnorr.machine d l q loadW baseVM).debit 1).bind _ |>.map _)
          rw [pay2.1]
          simp only [Option.bind_some, pure]
          have checked := ResidentSchnorr.policy_eq fetch stores (provider b) ctx d sized l q free owns resident checkW pay2.2
            baseVM verifies frame ord loop checkOffset (header.toNat % 16) program (after.skip 2) liveC a c m tail rawC
          rw [← checked]
          change ((ResidentSchnorr.call fetch stores (provider b) l q (Curves.curveArg selected) ord checkW
              (header.toNat % 16) program (after.skip 2)).bind _ |>.map _) =
            ((ResidentSchnorr.call fetch stores (provider b) l q (Curves.curveArg selected) ord checkW
              (header.toNat % 16) program (after.skip 2)).map _)
          cases ResidentSchnorr.call fetch stores (provider b) l q (Curves.curveArg selected) ord checkW
              (header.toNat % 16) program (after.skip 2) with
          | none => rfl
          | some out =>
            rcases out with ⟨cursor, paid, state⟩
            rfl

end RegScript.CSource.NativeResidentCurves
