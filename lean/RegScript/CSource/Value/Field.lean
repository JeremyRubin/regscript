import RegScript.CSource.Value.Inverse
import RegScript.CValueSlice
import RegScript.CSource.Value.Operands
import RegScript.Verifier.Source.Value

namespace RegScript.CSource.ValueField
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def bit := load "size_t" (param "bit" "size_t")
private def width := load "unsigned int" (param "width" "unsigned int")
private def avail := loaded "avail" "unsigned int"
private def extra := loaded "extra" "unsigned int"
private def value := variableRef "value" "unsigned int"
private def byteIndex := byteAt (param "data" "RsSpan")

private def start : Tree → Option (Nat × Nat)
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "BinaryOperator -:size_t"
      [a,.node "BinaryOperator %:size_t" [pos,n]]] => do
    guard (bit pos)
    return (← size a, ← size n)
  | _ => none

private def divisor : Tree → Option Nat
  | .node "BinaryOperator /:size_t" [pos,n] => do
    guard (bit pos)
    size n
  | _ => none

private def short : Tree → Bool
  | .node "CompoundAssignOperator >>=:unsigned int" [v,.node "BinaryOperator -:unsigned int" [a,w]] =>
    value v && avail a && width w
  | _ => false

/-- The second byte is promoted to signed int before the right shift.
The result converts back to unsigned before the two parts are joined. -/
private def spanning (d : Nat) : Tree → Option (Nat × Nat)
  | .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl extra:unsigned int" [.node "BinaryOperator -:unsigned int" [w,a]]],
      .node "BinaryOperator =:unsigned int" [dst,.node "BinaryOperator |:unsigned int" [
        .node "BinaryOperator <<:unsigned int" [v,e],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "BinaryOperator >>:int" [
          .node "ImplicitCastExpr IntegralCast:int" [byte],
          .node "BinaryOperator -:unsigned int" [.node "ImplicitCastExpr IntegralCast:unsigned int" [n],f]]]]]] => do
    let .node "BinaryOperator +:size_t" [idx,inc] ← byteIndex byte | none
    guard (width w && avail a && value dst && load "unsigned int" value v && extra e && extra f)
    guard ((← divisor idx) = d)
    return (← size inc,← number n)
  | _ => none

private def masked : Tree → Bool
  | .node "ReturnStmt" [.node "CStyleCastExpr IntegralCast:uint8_t" [
      .node "BinaryOperator &:unsigned int" [v,.node "BinaryOperator -:unsigned int" [
        .node "BinaryOperator <<:unsigned int" [.node "IntegerLiteral 1:unsigned int" [],w],
        .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "IntegerLiteral 1:int" []]]]]] =>
    load "unsigned int" value v && width w
  | _ => false

private def extract : Tree → Option Value.FieldSpec
  | .node "FunctionDecl static field:uint8_t (RsSpan, size_t, unsigned int)" [
      .node "ParmVarDecl data:RsSpan" [],.node "ParmVarDecl bit:size_t" [],
      .node "ParmVarDecl width:unsigned int" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl avail:unsigned int" [init]],
        .node "DeclStmt" [.node "VarDecl value:unsigned int" [
          .node "ImplicitCastExpr IntegralCast:unsigned int" [byte]]],
        .node "IfStmt" [.node "BinaryOperator <=:int" [w,a],one,two],ret]] => do
    let (total,modulus) ← start init
    let d ← divisor (← byteIndex byte)
    guard (width w && avail a && short one && masked ret)
    let (inc,remaining) ← spanning d two
    return ⟨total,modulus,d,inc,remaining⟩
  | _ => none

def decode := decodeHandler extract Value.FieldSpec.handler

theorem decode_iff (tree : Tree) (spec : Value.FieldSpec)
    (available : readLiteral spec.available = some spec.available)
    (modulus : readLiteral spec.modulus = some spec.modulus)
    (divide : readLiteral spec.divisor = some spec.divisor)
    (next : readLiteral spec.next = some spec.next)
    (remaining : readLiteral spec.remaining = some spec.remaining) :
    decode tree = some spec ↔ tree = spec.handler.tree false := by
  apply decodeHandler.exact_iff
  simp only [Value.FieldSpec.handler,Program.tree,
    show (w8.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    let (a,m) ← (do return (← readLiteral spec.available, ← readLiteral spec.modulus))
    let d ← readLiteral spec.divisor
    let (inc,r) ← (do
      guard ((← readLiteral spec.divisor) = d)
      return (← readLiteral spec.next, ← readLiteral spec.remaining))
    return (⟨a,m,d,inc,r⟩ : Value.FieldSpec)) = _
  simp only [available,modulus,divide,next,remaining,bind,pure,Option.bind_some,guard,if_true]

theorem decoded : (decode Value.importedField).isSome = true := by
  rw [Value.field_source]
  rfl

def rules := (decode Value.importedField).get decoded

theorem emitted : rules.handler = Value.field := by rfl

theorem round_trip : decode (Value.field.tree false) = some rules := by
  rw [← Value.field_source]
  exact (Option.some_get decoded).symm

theorem geometry : rules = ⟨8,8,8,1,8⟩ := by rfl

/-- In the short branch the next address can already be one past the
input. Only the spanning branch is allowed to dereference it. -/
theorem accesses {bit w len : Nat} (one : 1 ≤ w) (eight : w ≤ 8) (fits : bit+w ≤ 8*len) :
    let avail := rules.available - bit % rules.modulus
    let idx := bit / rules.divisor
    idx < len ∧ w < 32 ∧
      (w ≤ avail → avail-w < 32) ∧
      (avail < w → idx + rules.next < len ∧ w-avail < 32 ∧
        w-avail ≤ rules.remaining ∧ rules.remaining-(w-avail) < 32) := by
  rw [geometry]
  dsimp only
  omega

end RegScript.CSource.ValueField

namespace RegScript.CSource.BaseValue
open VM

private def fieldWord (a : UInt8) (next : Unit → UInt8) (off width : UInt8) : UInt8 :=
  let avail := ValueField.rules.available.toUInt32 - off.toUInt32
  let w := width.toUInt32
  let value := if w ≤ avail then a.toUInt32 >>> (avail - w) else
    let extra := w - avail
    (a.toUInt32 <<< extra) ||| ((next ()).toUInt32 >>> (ValueField.rules.remaining.toUInt32 - extra))
  (value &&& ((1 <<< w) - 1)).toUInt8

private theorem fieldWord_eq (a b off w : UInt8) (off8 : off < 8) (w1 : 0 < w) (w8 : w ≤ 8) :
    fieldWord a (fun _ => b) off w = (windowField a b (16 - (off + w)) w).toUInt8 := by
  have offL : off.toNat < 8 := off8
  have wL : 0 < w.toNat := w1
  have wH : w.toNat ≤ 8 := w8
  have os : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by simp only [← UInt8.toNat_inj, UInt8.reduceToNat]; omega
  have ws : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by simp only [← UInt8.toNat_inj, UInt8.reduceToNat]; omega
  have smallA : a.toNat < 256 := a.toNat_lt
  have smallB : b.toNat < 256 := b.toNat_lt
  have join (n m : Nat) (split : n + m = 8) :
      ((a.toNat <<< n) % 4294967296 ||| (b.toNat >>> m)) = (a.toNat <<< n) + (b.toNat >>> m) := by
    have bound : 2^n ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
    have exactA : a.toNat <<< n < 4294967296 := by
      have le := Nat.mul_le_mul (Nat.le_of_lt smallA) bound
      rw [Nat.shiftLeft_eq]; omega
    have low : b.toNat >>> m < 2^n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, split]
      exact smallB
    rw [Nat.mod_eq_of_lt exactA, ← Nat.shiftLeft_add_eq_or_of_lt low]
  have shift : ((16 : UInt8) - (off+w)).toNat = 16-(off.toNat+w.toNat) := by
    have le : off+w ≤ 16 := by simp [UInt8.le_iff_toNat_le, UInt8.toNat_add]; omega
    simp [UInt8.toNat_sub_of_le _ _ le, UInt8.toNat_add, Nat.mod_eq_of_lt (show off.toNat + w.toNat < 256 by omega)]
  have geom := windowField_toNat a b (16 - (off+w)) w (by omega) wH
  rw [shift] at geom
  have cap : 2^w.toNat ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) wH
  have truncate (v : UInt32) :
      ((v &&& ((1 <<< w.toUInt32)-1)).toUInt8).toNat = v.toNat % 2^w.toNat := by
    have power : ((1 : UInt32) <<< w.toUInt32).toNat = 2^w.toNat := by
      simp [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : w.toNat < 32),
        Nat.mod_eq_of_lt (by omega : 2^w.toNat < 2^32)]
    have one : (1 : UInt32) ≤ (1 <<< w.toUInt32) :=
      UInt32.le_iff_toNat_le.mpr (power ▸ Nat.two_pow_pos _)
    rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_sub_of_le _ _ one, power]
    change (v.toNat &&& (2^w.toNat - 1)) % 256 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) cap
  apply UInt8.toNat_inj.mp
  unfold fieldWord
  rw [ValueField.geometry]
  dsimp only
  rw [show (8 : Nat).toUInt32 = 8 from rfl]
  simp only [truncate, UInt16.toNat_toUInt8, geom]
  rcases os with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [UInt32.toNat_shiftRight,
      UInt32.toNat_shiftLeft, UInt32.toNat_or, UInt8.toNat_toUInt32]
  all_goals try simp (disch := decide) only [join]
  all_goals simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] <;> omega

/-- Select bytes by address. Only the spanning branch of the C helper
evaluates the load of the following byte. -/
def fieldAt (data : Bytes) (bit : Nat) (w : UInt8) : UInt8 :=
  match data.drop (bit / ValueField.rules.divisor) with
  | [] => 0
  | a :: tail => fieldWord a (fun _ => ((a :: tail).drop ValueField.rules.next).headD 0)
      (bit % ValueField.rules.modulus).toUInt8 w

theorem fieldAt_eq (data : Bytes) (bit : Nat) (w : UInt8) (w1 : 0 < w.toNat) (w8 : w.toNat ≤ 8)
    (fits : bit + w.toNat ≤ 8 * data.length) :
    fieldAt data bit w = UInt8.ofNat (field (unsigned data) (8*data.length) bit w.toNat) := by
  let i := bit / 8
  let pre := data.take i
  let off := (bit % 8).toUInt8
  have iSmall : i < data.length := (ValueField.accesses w1 w8 fits).1
  have len : pre.length = i := by simp [pre, Nat.min_eq_left (Nat.le_of_lt iSmall)]
  have offset : off.toNat = bit % 8 := Nat.mod_eq_of_lt (by omega)
  have align : 8*pre.length + off.toNat = bit := by rw [len, offset]; dsimp [i]; omega
  have low : off.toNat < 8 := by rw [offset]; omega
  have shift : (16 : UInt8) - (off + w) = UInt8.ofNat (16 - (off.toNat + w.toNat)) := by
    apply UInt8.toNat_inj.mp
    have le : off + w ≤ 16 := by
      simp only [UInt8.le_iff_toNat_le, UInt8.toNat_add, UInt8.reduceToNat]; omega
    rw [UInt8.toNat_sub_of_le _ _ le]
    simp only [UInt8.toNat_add, UInt8.toNat_ofNat']
    change 16 - ((off.toNat + w.toNat) % 256) = (16 - (off.toNat + w.toNat)) % 256
    omega
  have word (a b : UInt8) := fieldWord_eq a b off w
    (show off < 8 from low) (show 0 < w from w1) (show w ≤ 8 from w8)
  have splitData : pre ++ data.drop i = data := List.take_append_drop ..
  rw [fieldAt, ValueField.geometry]
  change (match data.drop i with | [] => 0 | a :: tail => fieldWord a (fun _ => tail.headD 0) off w) = _
  cases suffix : data.drop i with
  | nil =>
    have := List.length_drop (i := i) (l := data)
    rw [suffix] at this; simp at this; omega
  | cons a more =>
    cases more with
    | nil =>
      rw [suffix] at splitData
      have span : off.toNat + w.toNat ≤ 8 := by
        have size := congrArg List.length splitData
        simp at size; omega
      have geom := field_final_byte pre a off w low w1 span
      rw [align, splitData] at geom
      simp [word, shift, geom]
    | cons b rest =>
      rw [suffix] at splitData
      have dataEq : pre ++ [a,b] ++ rest = data := by simpa [List.append_assoc] using splitData
      have geom := field_two_bytes pre rest a b off w low w1 w8
      rw [align, dataEq] at geom
      simp [word, shift, geom]

end RegScript.CSource.BaseValue
