import RegScript.NativeMachine
import RegScript.COperand
import RegScript.CPolicyEncode

namespace RegScript.Native.Resident
open VM PolicyNumber CPolicyArithmetic CPolicyWord CPolicyEncode

private abbrev Related (ctx : Context) (budget : UInt32) (next : Resident) (st : Machine) :=
  next.Valid ctx budget ∧ next.view = st

private theorem write_related {ctx : Context} {budget : UInt32} {s : Resident}
    (h : s.Valid ctx budget) (dst : Nat) (bytes : Bytes) :
    Option.Rel (Related ctx budget) (s.write dst bytes) (s.view.write dst bytes) := by
  rw [← write_view h]
  cases out : s.write dst bytes with
  | none => exact .none
  | some next => exact .some ⟨write_valid h out, rfl⟩

private def source (st : Machine) (it : Option Nat) (sel : UInt8) :=
  operandValue st it.isSome (UInt8.ofNat (it.getD 0)) sel

private theorem source_eq {ctx : Context} {budget : UInt32} {s : Resident}
    (h : s.Valid ctx budget) (it : Option Nat) (sel : UInt8) :
    source s.view it sel = s.view.source it sel := by
  obtain ⟨_, owns⟩ := h.ownership
  rw [source, operandValue_eq _ _ _ _ owns.named]
  cases it with
  | none => rfl
  | some i =>
    have wrap : UInt8.ofNat (i % 256) = UInt8.ofNat i := by apply UInt8.toNat.inj; simp
    simp [Machine.source, wrap]

/-- Read both spans before decoding either word, as in policy.c. -/
private def pair (st : Machine) (it : Option Nat) (a b : UInt8) : Option (UInt64 × UInt64) := do
  let left ← source st it a
  let right ← source st it b
  let x ← decodeBits left
  let y ← decodeBits right
  return (x, y)

/-- MUL debits before operand lookup and writes the high limb first. -/
def mul (s : Resident) (it : Option Nat) (dst : Nat) (high a b : UInt8) : Option Resident := do
  guard (high.toNat ≤ 15)
  let paid ← s.debit 1
  let (x,y) ← pair paid.view it a b
  let mid ← paid.write high.toNat (encodeBits (highWord x y))
  mid.write dst (encodeBits (lowWord 0x20 x y))

private theorem mul_plan (ctx : Context) (frame : ExecFrame) (pc dst : Nat) (st : Machine)
    (high a b : UInt8) :
    policy ctx frame pc dst [0x20,high,a,b] st = (do
      guard (high.toNat ≤ 15)
      let paid ← st.debit 1
      let left ← st.source frame.ordinals.head? a
      let right ← st.source frame.ordinals.head? b
      let x ← decodeBits left
      let y ← decodeBits right
      let mid ← paid.write high.toNat (encodeBits (highWord x y))
      mid.write dst (encodeBits (lowWord 0x20 x y))) := by
  by_cases valid : high.toNat ≤ 15
  · simp only [guard, valid, if_true, pure, bind, Option.bind_some]
    cases ha : st.source frame.ordinals.head? a <;>
      cases hb : st.source frame.ordinals.head? b <;>
      cases hd : st.debit 1 <;>
      first | (simp [policy, ha, hb, hd]; done) | skip
    rename_i left right paid
    cases hx : decodeBits left <;> cases hy : decodeBits right <;>
      first | (simp [policy, ha, hb, hd, decode_eq, hx, hy]; done) | skip
    rename_i x y
    rw [mul_policy ctx frame pc dst high a b st left right x y ha hb
      (by simp [decode_eq,hx]) (by simp [decode_eq,hy])]
    rw [encode_word, encode_word]
    simp [hd, hx, hy]
  · have reg : ¬high.toNat < 15 := by omega
    have stack : high.toNat ≠ 15 := by omega
    have bad (m : Machine) (v : Bytes) : m.write high.toNat v = none := by
      by_cases fits : v.length ≤ 520 <;> simp [Machine.write, fits, reg, stack, guard, failure]
    simp [policy, valid, guard, failure, bad]


theorem mul_body {ctx : Context} {budget : UInt32} {s : Resident} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc dst : Nat) (high a b : UInt8) :
    Option.Rel (Related ctx budget) (s.mul frame.ordinals.head? dst high a b)
      (policy ctx frame pc dst [0x20,high,a,b] s.view) := by
  rw [mul_plan]
  by_cases valid : high.toNat ≤ 15
  · simp only [mul, valid, guard, if_true, pure, bind, Option.bind_some, ← debit_view]
    cases hd : s.debit 1 with
    | none => exact .none
    | some p =>
      have hp := debit_valid h hd
      have sources : p.view.source = s.view.source := by
        unfold debit at hd
        split at hd <;> cases hd
        rfl
      simp only [Option.map_some, Option.bind_some, pair, source_eq hp, sources]
      cases ha : s.view.source frame.ordinals.head? a <;>
        cases hb : s.view.source frame.ordinals.head? b <;>
        simp <;> try exact .none
      rename_i left right
      cases hx : decodeBits left <;> cases hy : decodeBits right <;>
        simp <;> try exact .none
      rename_i x y
      apply Refinement.bind_related (write_related hp _ _)
      rintro mid _ ⟨hm, rfl⟩
      exact write_related hm _ _
  · simp [mul, valid, guard, failure]

/-- The four single-result arithmetic bodies use the same operand decoder
and serialize the concrete low word through the native digit functions. -/
def arithmetic (s : Resident) (it : Option Nat) (dst : Nat) (kind a b : UInt8) :
    Option Resident := do
  let (x,y) ← pair s.view it a b
  s.write dst (encodeBits (lowWord kind x y))

private theorem arithmetic_plan (ctx : Context) (frame : ExecFrame) (pc dst : Nat) (st : Machine)
    (kind a b : UInt8) (op : kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7) :
    policy ctx frame pc dst [kind,a,b] st = (do
      let left ← st.source frame.ordinals.head? a
      let right ← st.source frame.ordinals.head? b
      let x ← decodeBits left
      let y ← decodeBits right
      st.write dst (encodeBits (lowWord kind x y))) := by
  cases ha : st.source frame.ordinals.head? a <;>
    cases hb : st.source frame.ordinals.head? b <;>
    first | (rcases op with rfl | rfl | rfl | rfl <;> simp [policy, ha, hb]; done) | skip
  rename_i left right
  cases hx : decodeBits left <;> cases hy : decodeBits right <;>
    first | (rcases op with rfl | rfl | rfl | rfl <;> simp [policy, ha, hb, decode_eq, hx, hy]; done) | skip
  rename_i x y
  rw [arithmetic_policy ctx frame pc dst kind a b st left right x y ha hb
    (by simp [decode_eq,hx]) (by simp [decode_eq,hy]) op, encode_word]
  simp [hx, hy]

theorem arithmetic_body {ctx : Context} {budget : UInt32} {s : Resident} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc dst : Nat) (kind a b : UInt8)
    (op : kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7) :
    Option.Rel (Related ctx budget) (s.arithmetic frame.ordinals.head? dst kind a b)
      (policy ctx frame pc dst [kind,a,b] s.view) := by
  rw [arithmetic_plan ctx frame pc dst s.view kind a b op]
  simp only [arithmetic, pair, source_eq h]
  cases ha : s.view.source frame.ordinals.head? a <;>
    cases hb : s.view.source frame.ordinals.head? b <;> simp <;> try exact .none
  rename_i left right
  cases hx : decodeBits left <;> cases hy : decodeBits right <;> simp <;> try exact .none
  exact write_related h _ _

/-- Complete decoded P_MUL dispatch. The low result may overwrite the
high result or either input. The stack-depth check runs at each write. -/
theorem mul_step {ctx : Context} {budget : UInt32} {s : Resident} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (header high a b : UInt8) (family : header.toNat / 16 = 11) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      ((s.debit 1).bind fun paid => paid.mul frame.ordinals.head? (header.toNat % 16) high a b)
      (execInstr ctx frame (.op pc header [0x20,high,a,b]) s.view) := by
  simp only [execInstr, family, if_true, ← debit_view]
  cases charged : s.debit 1 with
  | none => exact .none
  | some paid => exact mul_body (debit_valid h charged) frame pc _ high a b

theorem arithmetic_step {ctx : Context} {budget : UInt32} {s : Resident} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (header kind a b : UInt8) (family : header.toNat / 16 = 11)
    (op : kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      ((s.debit 1).bind fun paid => paid.arithmetic frame.ordinals.head? (header.toNat % 16) kind a b)
      (execInstr ctx frame (.op pc header [kind,a,b]) s.view) := by
  simp only [execInstr, family, if_true, ← debit_view]
  cases charged : s.debit 1 with
  | none => exact .none
  | some paid => exact arithmetic_body (debit_valid h charged) frame pc _ kind a b op

end RegScript.Native.Resident
