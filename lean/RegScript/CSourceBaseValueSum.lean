import RegScript.CSourceBaseValue
import RegScript.CValueOps

namespace RegScript.CSource.BaseValue
open VM MixedExec

private def uintLines (width shift : Nat) := [
  "static _Bool write_uint(Machine *m, unsigned int dst, uint64_t value, unsigned int width) {",
  "    uint8_t out[" ++ toString width ++ "];",
  "    if (!width || width > sizeof (out))", "        return 0;",
  "    for (unsigned int i = width; i > 0; --i) {", "        out[i - 1] = (uint8_t)value;",
  "        value >>= " ++ toString shift ++ ";", "    }",
  "    return value == 0 && rs_write_value(m, dst, (RsSpan){out, width});", "}"]

private def uintBody : {p : Nat × Nat // (cHandlerLines! "values.c" "write_uint") = uintLines p.1 p.2} :=
  ⟨(8,8), by decide +kernel⟩

/-- Serialize the low bytes from right to left and return the unconsumed word. -/
def uintLoop (shift : UInt64) : Nat → UInt64 → UInt64 × Bytes
  | 0, v => (v, [])
  | i+1, v =>
    let (rest, bytes) := uintLoop shift i (v >>> shift)
    (rest, bytes ++ [v.toUInt8])

theorem uintLoop_eq (width : Nat) (v : UInt64) :
    (uintLoop 8 width v).1.toNat = v.toNat / 256^width ∧
    (uintLoop 8 width v).2 = bigEndian v.toNat width := by
  induction width generalizing v with
  | zero => simp [uintLoop, bigEndian]
  | succ w ih =>
    obtain ⟨rem, bytes⟩ := ih (v >>> 8)
    simp only [uintLoop, rem, bytes, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod]
    constructor
    · simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · simp only [bigEndian, List.range_succ_eq_map, List.reverse_cons, List.map_append,
        ← List.map_reverse, List.map_map, List.map_cons, Nat.mul_zero, Nat.shiftRight_zero,
        List.map_nil]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]

def writeUint (e : Env σ) (s : State σ) (r : Reader) (dst : Nat) (v : UInt64)
    (width : UInt8) : Option (State σ) := do
  guard (1 ≤ width.toNat ∧ width.toNat ≤ uintBody.val.1)
  let (rest, bytes) := uintLoop uintBody.val.2.toUInt64 width.toNat v
  guard (rest = 0)
  put e s r dst bytes

theorem writeUint_eq (e : Env σ) (s : State σ) (r : Reader) (dst : Nat) (v : UInt64)
    (width : UInt8) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (live : r.Live e.program sizeMax) {tail : Bytes} (wire : r.unread e.program = tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (writeUint e s r dst v width)
      (do
        guard (1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ v.toNat < 256^width.toNat)
        (view e s).write dst (bigEndian v.toNat width.toNat)) := by
  have h := uintLoop_eq width.toNat v
  have zero : (uintLoop 8 width.toNat v).1 = 0 ↔ v.toNat < 256 ^ width.toNat := by
    rw [← UInt64.toNat_inj, h.1]
    change _ / _ = 0 ↔ _
    simp [Nat.div_eq_zero_iff]
  unfold writeUint
  dsimp only [uintBody]
  change Option.Rel _ ((guard _ : Option Unit) >>= fun _ =>
    (guard ((uintLoop 8 width.toNat v).1 = 0) : Option Unit) >>= fun _ =>
      put e s r dst (uintLoop 8 width.toNat v).2) _
  rw [h.2]
  by_cases bounds : 1 ≤ width.toNat ∧ width.toNat ≤ 8
  · by_cases fits : v.toNat < 256 ^ width.toNat
    · simpa [guard, bounds, fits, zero, bounds.1, bounds.2] using
        put_eq e s r dst (bigEndian v.toNat width.toNat) good live wire
    · simp [guard, bounds, fits, zero, failure]
  · have impossible : ¬(1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ v.toNat < 256^width.toNat) :=
      fun h => bounds ⟨h.1, h.2.1⟩
    simp [guard, bounds, impossible, failure]

private def sumLines (max : Nat) := [
  "static _Bool sum_abs(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan value;",
  "    uint8_t pivot, width;",
  "    if (!rs_operand(m, r, &value) || !rs_byte(r, &pivot) || !rs_byte(r, &width) || value.len > " ++
    toString max ++ " || !debit(m, value.len))", "        return 0;", "    unsigned int sum = 0;",
  "    for (size_t i = 0; i < value.len; ++i) {", "        unsigned int x = value.data[i];",
  "        sum += x >= pivot ? x - pivot : pivot - x;", "    }",
  "    return write_uint(m, dst, sum, width);", "}"]

private def sumBody : {max : Nat // (cHandlerLines! "values.c" "sum_abs") = sumLines max} :=
  ⟨64, by decide +kernel⟩

private def sumLoop (v : Bytes) (pivot : UInt8) : UInt32 :=
  v.foldl (fun acc b => acc + absTerm b pivot) 0

private theorem sumLoop_exact (v : Bytes) (pivot : UInt8) (bound : v.length ≤ 64) :
    (sumLoop v pivot).toNat = absTotal v pivot := by
  have fold (bs : Bytes) (a : Nat) :
      bs.foldl (fun acc b => acc + absTerm b pivot) a.toUInt32 =
      (bs.foldl (fun acc b => acc + (absTerm b pivot).toNat) a).toUInt32 := by
    induction bs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, ← ih]
      congr 1
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_add, Nat.mod_add_mod]
  have small := absTotal_bound v pivot
  unfold sumLoop
  rw [show (0 : UInt32) = (0 : Nat).toUInt32 from rfl, fold]
  exact UInt32.toNat_ofNat_of_lt' (by change absTotal v pivot < 2^32; omega)

def sumAbs (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (ord : Option UInt8)
    (dst : Nat) : Option (State σ) := do
  let (v, r) ← operand f e s ord s.code
  let (pivot, r) ← Reader.byte? e.program r
  let (width, r) ← Reader.byte? e.program r
  guard (v.length ≤ sumBody.val)
  let paid ← pay s v.length
  writeUint e paid r dst (sumLoop v pivot).toUInt64 width

theorem sumAbs_eq (f : Operand.Fetch σ) (e : Env σ) (s : State σ) (sized : Operand.Sized e.d)
    (ord : Option UInt8) (header sel pivot width : UInt8) (family : header.toNat / 16 = 10)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = sel :: pivot :: width :: tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (sumAbs f e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header [sel,pivot,width] (view e s)) := by
  obtain ⟨_, live₁, rest₁⟩ := advance good.1 wire
  obtain ⟨p, live₂, rest₂⟩ := advance live₁ rest₁
  obtain ⟨w, live₃, rest₃⟩ := advance live₂ rest₂
  unfold sumAbs
  rw [operand_eq f e s sized ord good good.1 wire]
  cases found : (view e s).source (ord.map UInt8.toNat) sel with
  | none => simp [base, family, found]
  | some v =>
    rw [sumAbs_base _ _ _ _ _ _ _ _ family found]
    simp only [Option.map_some, bind, Option.bind_some, p, w, sumBody]
    by_cases bound : v.length ≤ 64
    · have payLaw := pay_eq e s v.length good small
      cases lhs : pay s v.length <;> rw [lhs] at payLaw
      all_goals
        cases rhs : (view e s).debit v.length <;> rw [rhs] at payLaw
        all_goals first | cases payLaw | skip
      case none.none.none =>
        simp [guard, bound, failure]
      case some.some.some paid vm rel =>
        obtain ⟨_, fresh, rfl⟩ := rel
        have exactSum : (sumLoop v pivot).toUInt64.toNat = absTotal v pivot := by
          simp [sumLoop_exact v pivot bound]
        have finish := writeUint_eq e paid _ (header.toNat % 16) (sumLoop v pivot).toUInt64
          width fresh live₃ rest₃
        rw [exactSum] at finish
        by_cases widths : 1 ≤ width.toNat ∧ width.toNat ≤ 8
        · simpa [guard, bound, widths.1, widths.2, rhs, bind, pure, failure] using finish
        · have hw : ¬(1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ absTotal v pivot < 256^width.toNat) :=
            fun h => widths ⟨h.1, h.2.1⟩
          simpa [guard, bound, widths, hw, rhs, bind, pure, failure] using finish
    · simp [guard, bound, failure]

end RegScript.CSource.BaseValue
