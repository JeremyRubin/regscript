import RegScript.CSourceOperand
import RegScript.CSourceBorrowedWrite
import RegScript.CSourceCharge
import RegScript.CSourceCurves

namespace RegScript.CSource.ResidentSchnorr
open CellWrite VM

private structure Word where
  wideLiteral : Bool
  capacity : Nat
  signBit : Nat
  shift : Nat
  byteSign : Nat

private def Word.lines (w : Word) := [
  "static _Bool put_word(Machine *m, unsigned int dst, uint64_t bits) {",
  s!"    uint8_t encoded[{w.capacity}];", "    size_t n = 0;",
  "    _Bool negative = (bits & ((" ++ (if w.wideLiteral then "1ULL" else "1UL") ++
    ") << " ++ toString w.signBit ++ ")) != 0;",
  "    uint64_t magnitude = negative ? 0 - bits : bits;",
  s!"    for (; magnitude; magnitude >>= {w.shift})",
  "        encoded[n++] = (uint8_t)magnitude;",
  s!"    if (n && (encoded[n - 1] & {w.byteSign}))",
  s!"        encoded[n++] = negative ? {w.byteSign} : 0;", "    else if (negative)",
  s!"        encoded[n - 1] |= {w.byteSign};", "    return rs_write_value(m, dst, (RsSpan){encoded, n});", "}"]

private def word : {b : Word // cHandlerLines! "policy.c" "put_word" = b.lines} := by
  first
  | exact ⟨⟨true, 9, 63, 8, 128⟩, by decide +kernel⟩
  | exact ⟨⟨false, 9, 63, 8, 128⟩, by decide +kernel⟩

private def digits (shift : UInt64) : Nat → UInt64 → Option Bytes
  | 0, m => if m = 0 then some [] else none
  | n+1, m => if m = 0 then some [] else (digits shift n (m >>> shift)).map (m.toUInt8 :: ·)

/-- Reconstruct the bytes passed to rs_write_value by put_word.
The Schnorr provider supplies only the two _Bool values. -/
private def encoded (valid : Bool) : Option Bytes := do
  let w := word.val
  let bits : UInt64 := if valid then 1 else 0
  let neg := bits &&& (1 <<< w.signBit.toUInt64) != 0
  let magnitude := if neg then 0 - bits else bits
  let bs ← digits w.shift.toUInt64 w.capacity magnitude
  let sign := w.byteSign.toUInt8
  match bs.reverse with
  | [] => if neg then none else some []
  | high :: rest =>
    if high &&& sign != 0 then
      if bs.length < w.capacity then some (bs ++ [if neg then sign else 0]) else none
    else if neg then some (((high ||| sign) :: rest).reverse) else some bs

private theorem encoded_eq (b : Bool) : encoded b = some (boolValue b) := by
  cases b <;> decide +kernel

private def finish (stores : Providers σ) (l : Layout) (q : Dest.State σ) (w : Charge.Work)
    (dst cost : Nat) (verify : Unit → Option Bool) : Option (Charge.Work × Dest.State σ) := do
  let (true, paid) ← Charge.debit cost w | none
  let valid ← verify ()
  let bs ← encoded valid
  let next ← BorrowedWrite.write stores l q dst bs
  return (paid, next)

def machine (d : Decoder σ) (l : Layout) (q : Dest.State σ) (w : Charge.Work) (vm : Machine) :=
  (Dest.observe d l q).view {vm with work := w.remaining.toNat}

private theorem finish_eq (stores : Providers σ) (d : Decoder σ) (l : Layout) (q : Dest.State σ)
    (free : List Nat) (owns : (Dest.observe d l q).Valid free) (backed : Dest.Resident l q.memory)
    (w : Charge.Work) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (vm : Machine) (dst cost : Nat) (verify : Unit → Option Bool) :
    (finish stores l q w dst cost verify).map (fun (paid, next) => machine d l next paid vm) =
      (do let paid ← (machine d l q w vm).debit cost
          let valid ← verify ()
          paid.write dst (boolValue valid)) := by
  by_cases enough : cost ≤ w.remaining.toNat
  · obtain ⟨paid, debit, _, remaining⟩ := Charge.debit_accounting w cost budget enough
    cases verdict : verify () with
    | none => simp [finish, verdict, debit, machine, Native.Store.view, Machine.debit, enough]
    | some valid =>
      have eq := BorrowedWrite.write_eq stores d l q free owns backed
        {vm with work := w.remaining.toNat - cost} dst (boolValue valid)
      simp only [finish, debit, verdict, encoded_eq, bind, Option.bind_some]
      simp [machine, Machine.debit, Native.Store.view, enough, remaining, Function.comp_def] at eq ⊢
      rw [← eq]
      cases BorrowedWrite.write stores l q dst (boolValue valid) <;> rfl
  · have short : w.remaining.toNat < cost := by omega
    simp [finish, Charge.debit_eq, short, machine, Native.Store.view, Machine.debit, enough]

private theorem finish_preserves {stores : Providers σ} {d : Decoder σ} {l : Layout}
    {q next : Dest.State σ} {free : List Nat} (owns : (Dest.observe d l q).Valid free)
    (backed : Dest.Resident l q.memory) {w paid : Charge.Work} {dst cost : Nat}
    (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    {verify : Unit → Option Bool} (success : finish stores l q w dst cost verify = some (paid, next)) :
    (Dest.observe d l next).Valid (if dst = 15 then free.tail else free) ∧ Dest.Resident l next.memory ∧
      paid.spent.toNat + paid.remaining.toNat = w.spent.toNat + w.remaining.toNat := by
  simp only [finish, bind, Option.bind_eq_some_iff] at success
  obtain ⟨⟨ok, charged⟩, debit, rest⟩ := success
  cases ok with
  | false => contradiction
  | true =>
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨valid, _, bs, _, next', write, eq⟩ := rest
    cases eq
    obtain ⟨owned, resident⟩ := BorrowedWrite.preserves owns backed (by simp [BorrowedWrite.Live]) write
    have funds : cost ≤ w.remaining.toNat := by
      by_cases funds : cost ≤ w.remaining.toNat
      · exact funds
      · simp [Charge.debit_eq, Nat.lt_of_not_ge funds] at debit
    obtain ⟨_, charged', spent, remaining⟩ := Charge.debit_accounting w cost budget funds
    rw [debit] at charged'
    cases charged'
    exact ⟨owned, resident, by omega⟩

private def check (p : Curves.Provider) (arg : Curves.CurveArg)
    (k : Nat → (Unit → Option Bool) → Option α) : List Bytes → Option α
  | [pk, sig, msg] => Curves.schnorrInputs p arg pk sig msg k
  | _ => none

private theorem check_eq (p : Curves.Provider) (arg : Curves.CurveArg) (vs : List Bytes)
    (k : Nat → (Unit → Option Bool) → Option α)
    (s : Nat → (Unit → Option Bool) → Option β) (obs : α → β)
    (h : ∀ cost verdict, (k cost verdict).map obs = s cost verdict) :
    (check p arg k vs).map obs = check p arg s vs := by
  cases vs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c xs =>
        cases xs with
        | nil => exact Curves.schnorrInputs_map p arg a b c k s obs h
        | cons => rfl

/-- The real three operand calls run before either charging the machine,
invoking the curve provider, or writing the minimal Boolean result. -/
def call (fetch : Operand.Fetch σ) (stores : Providers σ) (p : Curves.Provider)
    (l : Layout) (q : Dest.State σ) (arg : Curves.CurveArg) (ord : Option UInt8)
    (w : Charge.Work) (dst : Nat) (program : Bytes) (r : Reader) :
    Option (Reader × Charge.Work × Dest.State σ) := do
  let (vs, next) ← Operand.readMany fetch l q.memory ord program 3 r
  let out ← check p arg (finish stores l q w dst) (vs.map (Operand.Borrow.bytes q.memory))
  return (next, out)

private theorem map_read {x : Option α} {y : Option β} (observe : α → β)
    {R : α → β → Prop} (h : Option.Rel R x y)
    (f : ∀ a b, R a b → observe a = b) : x.map observe = y := by
  cases h with
  | none => rfl
  | some eq => simp [f _ _ eq]

private theorem logical_reads (p : Curves.Provider) (arg : Curves.CurveArg) (frame : ExecFrame)
    (dst : Nat) (a b c : UInt8) (st : Machine) (tail : Bytes) :
    (([a,b,c].mapM (st.source frame.ordinals.head?)).map (fun vs => (vs, tail))).bind
      (fun (vs, rest) => (check p arg (fun cost verdict => do
        let paid ← st.debit cost
        let valid ← verdict ()
        paid.write dst (boolValue valid)) vs).map (fun next => (rest, next))) =
      (Curves.schnorr p arg frame dst a b c st).map (fun next => (tail, next)) := by
  cases h₁ : st.source frame.ordinals.head? a <;>
    cases h₂ : st.source frame.ordinals.head? b <;>
    cases h₃ : st.source frame.ordinals.head? c <;>
    simp [List.mapM_cons, h₁, h₂, h₃, Curves.schnorr, check]

/-- A source Schnorr instruction with fully resident cells agrees on
rejection, the three consumed selectors and the complete VM successor.
The provider contract concerns only the curve operation and its verdict. -/
theorem policy_eq (fetch : Operand.Fetch σ) (stores : Providers σ) (p : Curves.Provider)
    (ctx : Context) (provider : Curves.Implements p ctx) (d : Decoder σ) (sized : Operand.Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (backed : Dest.Resident l q.memory) (w : Charge.Work) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (vm : Machine) (domain : Curves.Reachable vm.curve) (frame : ExecFrame) (ord : Option UInt8)
    (loop : frame.ordinals.head? = ord.map UInt8.toNat) (offset dst : Nat)
    (program : Bytes) (r : Reader) {sizeMax : Nat} (live : r.Live program sizeMax)
    (a b c : UInt8) (tail : Bytes) (wire : r.unread program = a :: b :: c :: tail) :
    (call fetch stores p l q (Curves.curveArg vm.curve) ord w dst program r).map
      (fun (next, paid, after) => (next.unread program, machine d l after paid vm)) =
      (policy ctx frame offset dst [0x24,a,b,c] (machine d l q w vm)).map (fun next => (tail, next)) := by
  let st := machine d l q w vm
  let arg := Curves.curveArg vm.curve
  let logical := fun (cost : Nat) (verdict : Unit → Option Bool) => do
    let paid ← st.debit cost
    let valid ← verdict ()
    paid.write dst (boolValue valid)
  let project := fun (out : Charge.Work × Dest.State σ) => machine d l out.2 out.1 vm
  let see := fun (xs : List Operand.Borrow × Reader) => (xs.1.map (Operand.Borrow.bytes q.memory), xs.2.unread program)
  have inputs := Operand.readMany_eq fetch d sized l q free owns backed
    {vm with work := w.remaining.toNat} ord program 3 r live
  rw [wire] at inputs
  have reads : (Operand.readMany fetch l q.memory ord program 3 r).map see =
      (([a,b,c].mapM (st.source frame.ordinals.head?)).map (fun vs => (vs, tail))) := by
    have rel := map_read see inputs (fun _ _ h => Prod.ext h.2.1 h.2.2.2)
    simpa [st, machine, loop] using rel
  have use := logical_reads p arg frame dst a b c st tail
  rw [← Curves.schnorr_eq p ctx provider frame offset dst a b c st domain]
  change _ = (Curves.schnorr p arg frame dst a b c st).map _
  rw [← use, ← reads]
  cases selected : Operand.readMany fetch l q.memory ord program 3 r with
  | none => simp [call, selected]
  | some input =>
    obtain ⟨vs, reader⟩ := input
    let bs := vs.map (Operand.Borrow.bytes q.memory)
    have agreed := check_eq p arg bs (finish stores l q w dst) logical project
      (finish_eq stores d l q free owns backed w budget vm dst)
    simp only [call, selected, Option.map_some, Option.bind_some, bind, see]
    change _ = (check p arg logical bs).map _
    rw [← agreed]
    cases check p arg (finish stores l q w dst) bs <;> rfl

private theorem related_success {R : α → β → Prop} {x : α} {y : Option β}
    (h : Option.Rel R (some x) y) : ∃ b, R x b := by
  cases h with
  | some h => exact ⟨_, h⟩

/-- The next instruction can reuse the physical workspace after a
successful Schnorr verification, including after a false verdict. -/
theorem preserves {fetch : Operand.Fetch σ} {stores : Providers σ} {p : Curves.Provider}
    {d : Decoder σ} {l : Layout} {q after : Dest.State σ} {free : List Nat}
    (owns : (Dest.observe d l q).Valid free) (backed : Dest.Resident l q.memory)
    {arg : Curves.CurveArg} {ord : Option UInt8} {w paid : Charge.Work} {dst : Nat}
    {program : Bytes} {r next : Reader} {sizeMax : Nat} (live : r.Live program sizeMax)
    (sized : Operand.Sized d) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (success : call fetch stores p l q arg ord w dst program r = some (next, paid, after)) :
    next.Live program sizeMax ∧ (Dest.observe d l after).Valid (if dst = 15 then free.tail else free) ∧
      Dest.Resident l after.memory ∧ paid.spent.toNat + paid.remaining.toNat = w.spent.toNat + w.remaining.toNat := by
  simp only [call, bind, Option.bind_eq_some_iff] at success
  obtain ⟨⟨vs, reader⟩, read, out, used, result⟩ := success
  change some (reader, out) = some (next, paid, after) at result
  cases result
  have reads := Operand.readMany_eq fetch d sized l q free owns backed {} ord program 3 r live
  rw [read] at reads
  obtain ⟨_, good⟩ := related_success reads
  refine ⟨good.2.2.1, ?_⟩
  unfold check at used
  split at used
  · unfold Curves.schnorrInputs at used
    simp only [bind, Option.bind_eq_some_iff] at used
    obtain ⟨_, _, written⟩ := used
    exact finish_preserves owns backed budget written
  · contradiction

end RegScript.CSource.ResidentSchnorr
