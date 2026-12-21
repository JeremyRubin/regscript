import RegScript.RV64
import RegScript.RVLeaves
import RegScript.CSourceCharge

/-! The linked LP64 verifier passes the machine pointer in a0. The two
32-bit fields of its result begin at offsets 16 and 20. -/
namespace RegScript.RVCharge
open RV64 CSource.Charge

set_option maxRecDepth 4096

private theorem units_exec (m : Alu) (r : Registers) :
    run m (load unitsBytes 0) 4 0 r =
      .ret (m.divide (m.plus (m.plus (r 10) (r 11)) (2^64-1)) (r 11)) := by rfl

/-- Any positive divisor, including the byte and padded-block prices. -/
theorem call_units (r : Registers) {n width : Nat} (positive : 0 < width)
    (fits : n + width < 2^64) :
    (call unitsBytes 4 n width r).matches [] (RestrictedC.unitsProgram.eval n width) := by
  rw [call, units_exec, RestrictedC.units_eval]
  change divu (add (add n width) (2^64-1)) width = _
  rw [divu, if_neg (by omega), add, add, Nat.mod_eq_of_lt fits]
  apply congrArg (· / width)
  omega

private def stores (m : Alu) (p left cost : Nat) (done : Trace) : Trace :=
  .read 4 (m.plus p 16) fun spent =>
    .write 4 (m.plus p 16) (m.low (m.plus (m.signed 32 spent) cost))
      (.write 4 (m.plus p 20) (m.low (m.subWord left cost)) done)

private def subtract (m : Alu) (p cost : Nat) : Trace :=
  .read 4 (m.plus p 20) fun left =>
    let done := Trace.ret (m.xor (m.ltU left cost) 1)
    if left < cost then done else stores m p left cost done

private def repeated (m : Alu) (p n : Nat) : Trace :=
  if n = 0 then .ret (m.plus 0 0) else
  .read 4 (m.plus p 20) fun left =>
    let cost := m.right (m.plus n 7) 3
    if left ≥ cost then stores m p left cost (.ret (m.plus 0 1))
    else .ret (m.plus 0 0)

private theorem debit_exec (m : Alu) (r : Registers) :
    run m (load debitBytes 0) 10 0 r = subtract m (r 10) (r 11) := by rfl

private theorem repeat_exec (m : Alu) (r : Registers) :
    run m (load chargeRepeatBytes 0) 12 0 r = repeated m (r 10) (r 11) := by rfl

/-- Clang stores spent first, even though debitProgram updates remaining
first. Both values are computed from the original pair. -/
def events (p : Nat) (w : Work) (ok : Bool) (next : Work) : List Event :=
  .read 4 (p + 20) w.remaining.toNat ::
    if ok then [.read 4 (p + 16) w.spent.toNat,
      .write 4 (p + 16) next.spent.toNat, .write 4 (p + 20) next.remaining.toNat]
    else []

private theorem stores_exact {p n : Nat} {w : Work}
    (room : p + 24 ≤ 2^64) (funded : n ≤ w.remaining.toNat) :
    (stores rv p w.remaining.toNat n (.ret 1)).matches
      [.read 4 (p + 16) w.spent.toNat,
       .write 4 (p + 16) (w.spent + n.toUInt32).toNat,
       .write 4 (p + 20) (w.remaining - n.toUInt32).toNat] 1 := by
  have hs := w.spent.toNat_lt
  have hr := w.remaining.toNat_lt
  have nv : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  have enough : n.toUInt32 ≤ w.remaining := by simpa [UInt32.le_iff_toNat_le, nv]
  simp only [stores, rv, Trace.matches, Trace.reaches, true_and, and_true, UInt32.toNat_add,
    UInt32.toNat_sub_of_le _ _ enough, nv, add, subw, sx]
  split <;> split <;> omega

private theorem charge (p n : Nat) (w : Work) (room : p + 24 ≤ 2^64) :
    ∃ ok next, debit n w = some (ok, next) ∧
      (subtract rv p n).matches (events p w ok next) ok.toNat := by
  have hr := w.remaining.toNat_lt
  have addr : add p 20 = p + 20 := Nat.mod_eq_of_lt (by omega)
  by_cases h : w.remaining.toNat < n
  · refine ⟨false, w, by rw [debit_eq, if_pos h], ?_⟩
    simp [subtract, events, Trace.matches, Trace.reaches, rv, sltu, addr, h, hr]
  · rw [debit_eq, if_neg h]
    refine ⟨true, _, rfl, ?_⟩
    simp only [subtract, events, Trace.matches, Trace.reaches, rv, sltu, addr, h, if_false, if_true,
      true_and, hr]
    exact stores_exact room (by omega)

/-- No assumption on the sum of the two counters. The unsigned
arithmetic agrees even if spent wraps in an arbitrary input record. -/
theorem call_debit (r : Registers) (w : Work) {p n : Nat} (room : p + 24 ≤ 2^64)
    (_arg : n < 2^64) :
    ∃ ok next, debit n w = some (ok, next) ∧
      (call debitBytes 10 p n r).matches (events p w ok next) ok.toNat := by
  rw [call, debit_exec]
  exact charge p n w room

/-- Zero length returns before even reading the budget. The two other
paths refine exactly the same charge as a call of debit. -/
theorem call_repeat (r : Registers) (w : Work) (len : UInt8) {p : Nat}
    (room : p + 24 ≤ 2^64) :
    ∃ ok next, chargeRepeat .word64 len w = some (ok, next) ∧
      (call chargeRepeatBytes 12 p len.toNat r).matches
        (if len.toNat = 0 then [] else events p w ok next) ok.toNat := by
  rw [call, repeat_exec, repeat_eq, VM.CControl.charge_correct]
  have small := len.toNat_lt
  change ∃ ok next, _ ∧ (repeated rv p len.toNat).matches _ _
  by_cases z : len.toNat = 0
  · exact ⟨false, w, by simp [z], by simp [repeated, z, Trace.matches, Trace.reaches, rv, add]⟩
  have pos : 0 < len.toNat := by omega
  have short : VM.units len.toNat ≠ 65535 := by unfold VM.units; omega
  have cost : add len.toNat 7 >>> 3 = VM.units len.toNat := by
    rw [Nat.shiftRight_eq_div_pow, add, Nat.mod_eq_of_lt (by omega)]
    rfl
  have same : repeated rv p len.toNat = subtract rv p (VM.units len.toNat) := by
    simp only [repeated, z, if_false, subtract, rv, cost]
    congr 1
    funext left
    by_cases h : left < VM.units len.toNat
    · simp [h, Nat.not_le_of_lt h, sltu, add]
    · simp [h, Nat.le_of_not_lt h, sltu, add]
  simp only [same, z, pos, if_true, if_false, short, false_or]
  simpa only [debit_eq, gt_iff_lt] using charge p (VM.units len.toNat) w room

end RegScript.RVCharge
