import RegScript.CSourceBaseExec
import RegScript.CSourceOperand
import RegScript.CSourceCharge
import RegScript.CSourcePolicyRead

namespace RegScript.CSource.VerifyEqual
open VM CellWrite

private structure Comparison where
  literal : UInt8
  width : Nat

private def Comparison.lines (b : Comparison) : List String := [
  "static _Bool verify_equal(Machine *m, Reader *r, unsigned int dst) {",
  "    uint8_t selector, length;", "    RsSpan left, right;",
  "    if (!rs_source(m, (uint8_t)dst, &left) || !rs_byte(r, &selector))", "        return 0;",
  "    if (selector == " ++ toString b.literal.toNat ++ ") {",
  "        if (!rs_byte(r, &length) || !rs_take(r, length, &right))", "            return 0;",
  "    } else if (!rs_source(m, selector, &right))", "        return 0;",
  s!"    return debit(m, units(left.len > right.len ? left.len : right.len, {b.width})) && left.len == right.len && (!left.len || !memcmp(left.data, right.data, left.len));",
  "}"]

private def imported : {b : Comparison // (cHandlerLines! "values.c" "verify_equal") = b.lines} :=
  ⟨⟨255, 8⟩, by decide +kernel⟩

private def source (f : Operand.Fetch σ) (l : Layout) (q : Dest.State σ) (ord : Option UInt8)
    (sel : UInt8) :=
  (Operand.source f l q.memory ord sel).map (Operand.Borrow.bytes q.memory)

private theorem source_eq (f : Operand.Fetch σ) (d : Decoder σ) (sized : Operand.Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (res : Dest.Resident l q.memory) (vm : Machine) (ord : Option UInt8) (sel : UInt8) :
    source f l q ord sel = ((Dest.observe d l q).view vm).source (ord.map UInt8.toNat) sel := by
  have rel := Operand.source_eq f d sized l q free owns res vm ord sel
  unfold source
  cases a : Operand.source f l q.memory ord sel <;> rw [a] at rel
  all_goals
    cases b : ((Dest.observe d l q).view vm).source (ord.map UInt8.toNat) sel <;> rw [b] at rel
    all_goals first | rfl | cases rel
  exact congrArg some ‹_ ∧ _›.2

private def right (f : Operand.Fetch σ) (l : Layout) (q : Dest.State σ) (ord : Option UInt8)
    (program : Bytes) (r : Reader) : Option (Bytes × Reader) := do
  let (selector, rest) ← Reader.byte? program r
  if selector = imported.val.literal then do
    let (length, rest) ← Reader.byte? program rest
    PolicyRead.payload rest program length.toNat
  else do
    let bytes ← source f l q ord selector
    return (bytes, rest)

private def compare (abi : Charge.SizeABI) (w : Charge.Work) (left right : Bytes) : Option Charge.Work := do
  let n := if left.length > right.length then left.length else right.length
  let (ok, paid) ← Charge.debit (Charge.spanUnits abi n imported.val.width) w
  guard ok
  guard (left.length = right.length)
  guard (left.isEmpty || left.take left.length == right.take left.length)
  return paid

def call (abi : Charge.SizeABI) (f : Operand.Fetch σ) (l : Layout) (q : Dest.State σ) (ord : Option UInt8)
    (dst : Nat) (program : Bytes) (r : Reader) (w : Charge.Work) : Option (Reader × Charge.Work) := do
  let left ← source f l q ord dst.toUInt8
  let (right, next) ← right f l q ord program r
  return (next, ← compare abi w left right)

inductive Encoding where
  | selected (sel : UInt8) (short : sel ≠ 255)
  | literal (n : UInt8) (value : Bytes) (size : value.length = n.toNat)

def Encoding.bytes : Encoding → Bytes
  | .selected sel _ => [sel]
  | .literal n value _ => 255 :: n :: value

private def compareVM (vm : Machine) (left right : Bytes) : Option Machine := do
  let paid ← vm.debit (units (max left.length right.length))
  guard (left == right)
  return paid

private theorem finish_eq (abi : Charge.SizeABI) (left right : Bytes) (bounded : max left.length right.length ≤ 520) (w : Charge.Work)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) (vm : Machine) (work : vm.work = w.remaining.toNat) :
    Option.Rel (fun paid next => paid.spent.toNat = w.spent.toNat + units (max left.length right.length) ∧
      paid.spent.toNat + paid.remaining.toNat = w.spent.toNat + w.remaining.toNat ∧
      {vm with work := paid.remaining.toNat} = next)
      (compare abi w left right)
      (compareVM vm left right) := by
  unfold compareVM
  have cmp : (if left.length > right.length then left.length else right.length) =
      max left.length right.length := by split <;> omega
  have charge := Charge.spanUnits_eq abi _ bounded
  unfold compare
  dsimp only
  rw [cmp, show imported.val.width = 8 from rfl, charge]
  let cost := units (max left.length right.length)
  by_cases funds : cost ≤ w.remaining.toNat
  · obtain ⟨paid, charged, spent, remains⟩ := Charge.debit_accounting w cost budget funds
    change units (max left.length right.length) ≤ w.remaining.toNat at funds
    simp only [cost] at charged spent remains
    simp only [charged, Machine.debit, work, funds, if_true, guard, pure, bind,
      Option.bind_some]
    by_cases eq : left = right
    · subst right
      simp only [Nat.max_self] at remains spent funds
      simp [spent, remains]; omega
    · by_cases length : left.length = right.length
      · have nonempty : left.isEmpty = false := by
          cases left with
          | nil => have empty := List.length_eq_zero_iff.mp length.symm; exact (eq empty.symm).elim
          | cons => rfl
        have allLeft : left.take right.length = left := by rw [← length]; simp
        simp [eq, length, nonempty, allLeft, failure]
      · simp [eq, length, failure]
  · change ¬ units (max left.length right.length) ≤ w.remaining.toNat at funds
    simp [Charge.debit_eq, Nat.lt_of_not_ge funds, Machine.debit, work, funds, guard, failure]

private theorem rhs (f : Operand.Fetch σ) (l : Layout) (q : Dest.State σ)
    (ord : Option UInt8) (program : Bytes) (r : Reader) (enc : Encoding) (tail : Bytes)
    {max : Nat} (backed : r.Live program max) (input : r.unread program = enc.bytes ++ tail) :
    right f l q ord program r =
      ((match enc with | .literal _ v _ => some v | .selected sel _ => source f l q ord sel).map
        (fun bs => (bs, r.skip enc.bytes.length))) := by
  unfold right
  rw [PolicyRead.byte_step backed, input]
  cases enc with
  | selected sel small => simp [Encoding.bytes, imported, small, Option.map_eq_bind, Function.comp_def]
  | literal n v size =>
    have one : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length backed, input]; simp [Encoding.bytes]
    have two : 2 ≤ r.len - r.pos := by rw [← Reader.unread_length backed, input]; simp [Encoding.bytes]
    have r1 := Reader.skip_live backed one
    have r2 := Reader.skip_live backed two
    have rest1 := Reader.unread_skip r 1 program
    have rest2 := Reader.unread_skip r 2 program
    rw [input] at rest1 rest2
    simp only [Encoding.bytes, List.cons_append, List.drop_succ_cons, List.drop_zero] at rest1 rest2
    have add (a b : Nat) : (r.skip a).skip b = r.skip (a + b) := by simp [Reader.skip, Nat.add_assoc]
    simp [Encoding.bytes, imported, PolicyRead.byte_step r1, rest1, add, PolicyRead.payload_step r2,
      rest2, ← size, Nat.add_comm, Nat.add_left_comm]

theorem call_reader {abi : Charge.SizeABI} {f : Operand.Fetch σ} {l : Layout} {q : Dest.State σ}
    {ord : Option UInt8} {dst : Nat} {mem : Bytes} {r : Reader} {w : Charge.Work}
    (enc : Encoding) (tail : Bytes) {max : Nat} (live : r.Live mem max)
    (input : r.unread mem = enc.bytes ++ tail) {next paid}
    (got : call abi f l q ord dst mem r w = some (next,paid)) : next = r.skip enc.bytes.length := by
  unfold call at got
  rw [rhs f l q ord mem r enc tail live input] at got
  simp only [bind, pure, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
    Option.some.injEq, Prod.mk.injEq] at got
  grind

private def value (get : UInt8 → Option Bytes) : Encoding → Option Bytes
  | .literal _ v _ => some v
  | .selected sel _ => get sel

private theorem logical (ctx : Context) (ord : Option UInt8) (header : UInt8)
    (family : header.toNat / 16 = 12) (enc : Encoding) (vm : Machine) :
    base ctx (ord.map UInt8.toNat) header enc.bytes vm =
      (do
        let get := vm.source (ord.map UInt8.toNat)
        let left ← get (header.toNat % 16).toUInt8
        let right ← value get enc
        compareVM vm left right) := by
  cases enc with
  | selected sel distinct => simp [base, family, Encoding.bytes, value, compareVM, distinct, guard]
  | literal n v size => simp [base, family, Encoding.bytes, value, compareVM, size, guard]

/-- The physical source and literal handlers compare the same bytes as the
VM, account for the exact charge, and leave both registers and stack intact.
The code cursor advances to the first byte of the unmodified suffix. -/
theorem call_eq (abi : Charge.SizeABI) (f : Operand.Fetch σ) (d : Decoder σ) (sized : Operand.Sized d)
    (l : Layout) (q : Dest.State σ) (ord : Option UInt8) (free : List Nat)
    (owns : (Dest.observe d l q).Valid free) (res : Dest.Resident l q.memory)
    (ctx : Context) (vm : Machine) (header : UInt8) (family : header.toNat / 16 = 12)
    (program : Bytes) (r : Reader) (enc : Encoding) (tail : Bytes)
    {max : Nat} (backed : r.Live program max) (input : r.unread program = enc.bytes ++ tail)
    (w : Charge.Work) (work : vm.work = w.remaining.toNat)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) :
    let st := (Dest.observe d l q).view vm
    Option.Rel (fun (out : Reader × Charge.Work) m =>
      out.1.Live program max ∧ out.1.unread program = tail ∧
      out.2.spent.toNat + out.2.remaining.toNat = w.spent.toNat + w.remaining.toNat ∧
      {st with work := out.2.remaining.toNat} = m)
      (call abi f l q ord (header.toNat % 16) program r w)
      (base ctx (ord.map UInt8.toNat) header enc.bytes st) := by
  intro st
  have physical := rhs f l q ord program r enc tail backed input
  change right f l q ord program r = (value (source f l q ord) enc).map _ at physical
  have sourceLaw := funext (source_eq f d sized l q free owns res vm ord)
  change source f l q ord = st.source (ord.map UInt8.toNat) at sourceLaw
  have fit : enc.bytes.length ≤ r.len - r.pos := by
    rw [← Reader.unread_length backed, input]; simp
  have advanced := Reader.unread_skip r enc.bytes.length program
  rw [input, List.drop_left] at advanced
  rw [logical ctx ord header family]
  unfold call
  rw [physical, sourceLaw]
  dsimp only
  cases a : st.source (ord.map UInt8.toNat) (header.toNat % 16).toUInt8 with
  | none => exact .none
  | some left =>
    cases b : value (st.source (ord.map UInt8.toNat)) enc with
    | none => exact .none
    | some right =>
      simp only [Option.map_some, bind, pure, Option.bind_some]
      have size (sel : UInt8) (bs : Bytes) (got : st.source (ord.map UInt8.toNat) sel = some bs) :
          bs.length ≤ 520 := by
        simp only [Machine.source] at got
        split at got
        · cases got; exact owns.named _
        split at got
        · cases got; simp
        split at got
        · cases got; simp; omega
        split at got
        · cases ord <;> cases got; simp
        · contradiction
      have sr : right.length ≤ 520 := by
        cases enc with
        | selected sel ne => exact size _ _ b
        | literal n v len =>
          change some v = some right at b
          cases b; rw [len]; have := n.toNat_lt; omega
      have rel := finish_eq abi left right (Nat.max_le.mpr ⟨size _ _ a, sr⟩) w budget st work
      cases paid : compare abi w left right with
      | none =>
        rw [paid] at rel
        cases h : compareVM st left right with
        | none => exact .none
        | some m => rw [h] at rel; cases rel
      | some charged =>
        rw [paid] at rel
        cases h : compareVM st left right with
        | none => rw [h] at rel; cases rel
        | some m =>
          rw [h] at rel
          cases rel with
          | some eq => exact .some ⟨Reader.skip_live backed fit, advanced, eq.2⟩

end RegScript.CSource.VerifyEqual
