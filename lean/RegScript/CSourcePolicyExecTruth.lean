import RegScript.CSourcePolicyExecInputs
import RegScript.CSourcePolicyExecScalar

namespace RegScript.CSource.PolicyExec
open VM MixedExec

private def truthLines (sign : Nat) := [
  "static _Bool truth(RsSpan a) {",
  "    for (size_t i = 0; i < a.len; ++i) {",
  s!"        if (a.data[i] && (i + 1 < a.len || a.data[i] != {sign}))",
  "            return 1;", "    }", "    return 0;", "}"]

private def sign : {n : Nat // cHandlerLines! "policy.c" "truth" = truthLines n} :=
  ⟨128, by decide +kernel⟩

private def truth : Bytes → Bool
  | [] => false
  | x :: xs => (x != 0 && (!xs.isEmpty || x != sign.val.toUInt8)) || truth xs

private theorem truth_snoc (pre : Bytes) (last : UInt8) : truth (pre ++ [last]) =
    (!pre.all (· == 0) || CPolicyScalar.truthByte last true) := by
  induction pre with
  | nil => simp [truth, sign, CPolicyScalar.truthByte]
  | cons x pre ih =>
    have nonempty : (pre ++ [last]).isEmpty = false := by cases pre <;> rfl
    simp [truth, ih, nonempty, Bool.or_assoc, bne]

private theorem truth_eq (v : Bytes) : truth v = scriptTruthy v := by
  cases rv : v.reverse with
  | nil =>
    have eq : v = [] := by simpa using congrArg List.reverse rv
    subst v
    rfl
  | cons b rest =>
    have eq : v = rest.reverse ++ [b] := by simpa using congrArg List.reverse rv
    rw [eq, truth_snoc, CPolicyScalar.truth_snoc]

def truthOp (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (kind : UInt8)
    (binary : Bool) :=
  inputs e s ord binary fun a b next => do
    let w ← pay (Charge.spanUnits e.abi (borrowLen a + borrowLen b) 8) next.work
    let x := truth (a.bytes next.cells.memory)
    let y := truth (b.bytes next.cells.memory)
    let st := {next with work := w}
    if binary then
      putBool e st dst (if kind == 0x08 then x && y else x || y)
    else if kind == 0x13 then
      if x then some st else none
    else putBool e st dst (if kind == 0x0a then !x else x)

theorem truthOp_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (op : CPolicyScalar.TruthOp) (a b : UInt8) (tail : Bytes) (frame : ExecFrame) (offset : Nat)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = (if op.binary then [a,b] else [a]) ++ tail)
    (zero : op.code = 0x13 → dst = 0) (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail sizeMax budget) (truthOp e s ord dst op.code op.binary)
      (policy e.ctx frame offset dst (if op.binary then [op.code,a,b] else [op.code,a]) (view e s)) := by
  rw [CPolicyScalar.truth_policy, ← ordinal]
  apply inputs_eq e s ord op.binary a b tail good wire
  intro code x y bx bys endCode valid vx vy ex ey boundX boundY unary
  rw [borrowLen_eq vx, borrowLen_eq vy, ex, ey, spanUnits_pair _ _ (by omega)]
  apply relBind (pay_eq e {s with code} (units (bx.length + bys.length)) valid small)
  intro w vm h
  change Option.Rel _ (if op.binary then _ else _) _
  simp only [truth_eq, ← h.2]
  cases op with
  | truth | not | both | either =>
    simp [CPolicyScalar.TruthOp.binary, CPolicyScalar.TruthOp.code, CPolicyScalar.truthResult]
    simpa only [endCode] using putBool_eq e {s with code, work := w} dst _ h.1
  | verify =>
    have z := zero rfl
    simp [CPolicyScalar.TruthOp.binary, CPolicyScalar.TruthOp.code, CPolicyScalar.truthResult, z]
    cases result : scriptTruthy bx
    · exact .none
    · exact .some ⟨endCode, h.1, rfl⟩

def equal (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :=
  inputs e s ord true fun a b next => do
    let n := if borrowLen a > borrowLen b then borrowLen a else borrowLen b
    let w ← pay (Charge.spanUnits e.abi n 8) next.work
    let x := a.bytes next.cells.memory
    let y := b.bytes next.cells.memory
    putBool e {next with work := w} dst
      (borrowLen a == borrowLen b && (borrowLen a == 0 || x.take (borrowLen a) == y.take (borrowLen a)))

theorem equal_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (a b : UInt8) (tail : Bytes) (frame : ExecFrame) (offset : Nat) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = a :: b :: tail) (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail sizeMax budget) (equal e s ord dst)
      (policy e.ctx frame offset dst [2,a,b] (view e s)) := by
  rw [CPolicyScalar.equal_policy, ← ordinal]
  apply inputs_eq e s ord true a b tail good wire
  intro code x y bx bys endCode valid vx vy ex ey boundX boundY _
  rw [borrowLen_eq vx, borrowLen_eq vy, ex, ey]
  have n : (if bx.length > bys.length then bx.length else bys.length) = max bx.length bys.length := by
    split <;> omega
  simp only [n]
  rw [Charge.spanUnits_eq _ _ (by omega)]
  apply relBind (pay_eq e {s with code} _ valid small)
  intro w vm h
  have cmp : (bx.length == bys.length && (bx.length == 0 || bx.take bx.length == bys.take bx.length)) =
      (bx == bys) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨length, empty | prefixes⟩
      · have lhs := List.length_eq_zero_iff.mp empty
        have rhs := List.length_eq_zero_iff.mp (length ▸ empty)
        exact lhs.trans rhs.symm
      · simpa [List.take_of_length_le (show bys.length ≤ bx.length by omega)] using prefixes
    · rintro rfl
      exact ⟨rfl, Or.inr rfl⟩
  simp only [cmp, ← h.2]
  simpa only [endCode] using putBool_eq e {s with code, work := w} dst (bx == bys) h.1

end RegScript.CSource.PolicyExec
