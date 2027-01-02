import RegScript.CSource.Clang.WordHandler
import RegScript.CSource.Value.Inverse
import RegScript.CValueJoinBits
import RegScript.CSource.Value.Calls
import RegScript.Verifier.Source.Value

namespace RegScript.CSource.ValueJoin
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def inputs : Tree → Option (Nat × Nat × Nat)
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
        .node "BinaryOperator >:int" [x,n],a],b],hi],lo] => do
    guard (promoted "shift" x && maskedSource "high" "x" a && maskedSource "low" "y" b)
    return (← longer "high" hi,← longer "low" lo,← number n)
  | _ => none

private def read (name : String) : Tree → Bool
  | .node "CallExpr:uint64_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:uint64_t (*)(RsSpan)"
        [.node "DeclRefExpr FunctionDecl read_uint:uint64_t (RsSpan)" []],v] =>
    loaded name "RsSpan" v
  | _ => false

private def edge : Tree → Option (Nat × UInt64)
  | .node "IfStmt" [.node "BinaryOperator ==:int" [s,n],
      .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
        .node "BinaryOperator &&:int" [.node "BinaryOperator ==:int" [
          a,.node "ImplicitCastExpr IntegralCast:uint64_t" [zero]],
          .node "ImplicitCastExpr IntegralCast:int" [call]]]]] => do
    guard (promoted "shift" s && loaded "a" "uint64_t" a &&
      loaded "b" "uint64_t" (← writeWord call))
    return (← number n,(← number zero).toUInt64)
  | _ => none

/-- The type of the UINT64_MAX operand and the shift result must agree. -/
private def maximum : Tree → Option WordABI
  | .node "BinaryOperator >>:unsigned long long" [
      .node "IntegerLiteral 18446744073709551615:unsigned long long" [],s] => do
    guard (promoted "shift" s)
    return .ullong
  | .node "BinaryOperator >>:unsigned long" [
      .node "IntegerLiteral 18446744073709551615:unsigned long" [],s] => do
    guard (promoted "shift" s)
    return .ulong
  | _ => none

private def overflow : Tree → Option WordABI
  | .node "BinaryOperator ||:int" [.node "BinaryOperator >>:uint64_t" [b,s],
      .node "BinaryOperator >:int" [a,maxWord]] => do
    guard (loaded "b" "uint64_t" b && promoted "shift" s && loaded "a" "uint64_t" a)
    maximum maxWord
  | _ => none

private def pack : Tree → Bool
  | .node "BinaryOperator |:uint64_t" [.node "BinaryOperator <<:uint64_t" [a,s],b] =>
    loaded "a" "uint64_t" a && promoted "shift" s && loaded "b" "uint64_t" b
  | _ => false

private def extract (tree : Tree) : Option (WordABI × Value.JoinBitsSpec) := do
  let [.node "DeclStmt" [.node "VarDecl high:RsSpan" [],.node "VarDecl low:RsSpan" []],
       .node "DeclStmt" [.node "VarDecl x:uint8_t" [],.node "VarDecl y:uint8_t" [],
         .node "VarDecl shift:uint8_t" []],
       fields,.node "DeclStmt" [.node "VarDecl width:unsigned int" [_]],_,
       check,.node "DeclStmt" [.node "VarDecl a:uint64_t" [a],.node "VarDecl b:uint64_t" [b]],
       full,over,.node "ReturnStmt" [write]] ← handler "join_bits" tree | none
  let .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [x,y],s] ←
    DirectoryLoop.reject fields | none
  guard (readByte "x" x && readByte "y" y && readByte "shift" s)
  let abi ← overflow (← DirectoryLoop.reject over)
  guard (read "high" a && read "low" b && pack (← writeWord write))
  let (hi,lo,limit) ← inputs (← DirectoryLoop.reject check)
  let (bits,empty) ← edge full
  return (abi,⟨hi,lo,limit,bits,empty⟩)

def decode := decodeWordHandler extract Value.JoinBitsSpec.handler

/-- Preserve the ABI in the result. The two encodings of UINT64_MAX
agree in value but have distinct types in Clang. -/
theorem decode_iff (tree : Tree) (abi : WordABI) (spec : Value.JoinBitsSpec)
    (high : readLiteral spec.high = some spec.high)
    (low : readLiteral spec.low = some spec.low)
    (limit : readLiteral spec.limit = some spec.limit)
    (full : readLiteral spec.full = some spec.full)
    (empty : readLiteral spec.empty.toNat = some spec.empty.toNat) :
    decode tree = some (abi,spec) ↔ tree = spec.handler.tree false abi := by
  rw [decode,decodeWordHandler,Option.filter_eq_some_iff,Tree.same_iff]
  refine ⟨And.right, fun eq => ⟨eq.symm ▸ ?_,eq⟩⟩
  simp only [Value.JoinBitsSpec.handler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  suffices (do
    let (hi,lo,cap) ← (do
      return (← readLiteral spec.high,← readLiteral spec.low,← readLiteral spec.limit))
    let (width,zero) ← (do
      return (← readLiteral spec.full,(← readLiteral spec.empty.toNat).toUInt64))
    return (abi,(⟨hi,lo,cap,width,zero⟩ : Value.JoinBitsSpec))) = some (abi,spec) by
    cases abi <;> exact this
  simp only [high,low,limit,full,empty,bind,pure,Option.bind_some,Nat.toUInt64,UInt64.ofNat_toNat]

theorem decoded : (decode Value.importedJoinBits).isSome = true := by
  obtain ⟨abi,tree⟩ := Value.join_bits_source
  rw [tree]
  cases abi <;> rfl

def program := (decode Value.importedJoinBits).get decoded
def rules := program.2

theorem fields : rules = ⟨8,8,64,64,0⟩ := by rfl

theorem emitted : rules.handler = Value.joinBits := by rfl

theorem round_trip (abi : WordABI) : decode (Value.joinBits.tree false abi) = some (abi,rules) := by
  cases abi <;> rfl

/-- C never shifts by the word width. In particular, the edge check
cannot be folded into a modulo-64 shift by the Lean evaluator. -/
theorem shift_safe (s : UInt8) (small : s.toNat ≤ rules.limit)
    (ordinary : s.toNat ≠ rules.full) : s.toNat < 64 := by
  rw [fields] at small ordinary
  change s.toNat ≤ 64 at small
  change s.toNat ≠ 64 at ordinary
  omega

end RegScript.CSource.ValueJoin

namespace RegScript.CSource.BaseValue
open VM

def joinWord (a b : UInt64) (shift : UInt8) : Option UInt64 := do
  guard (shift.toNat ≤ ValueJoin.rules.limit)
  if shift.toNat = ValueJoin.rules.full then
    guard (a = ValueJoin.rules.empty)
    return b
  guard (b >>> shift.toUInt64 = 0)
  guard (a ≤ ((18446744073709551615 : UInt64) >>> shift.toUInt64))
  return (a <<< shift.toUInt64) ||| b

private theorem fits {a b s : Nat} (range : s < 64) (low : b < 2^s) :
    a ≤ (2^64 - 1) / 2^s ↔ (a <<< s) + b < 2^64 := by
  have p : 0 < 2^s := Nat.two_pow_pos _
  have factor : 2^64 = 2^(64-s) * 2^s := by rw [← Nat.pow_add]; congr 1; omega
  have quot : (a * 2^s + b) / 2^s = a := by
    rw [Nat.mul_comm a _, Nat.mul_add_div p, Nat.div_eq_of_lt low, Nat.add_zero]
  rw [Nat.le_div_iff_mul_le p, Nat.shiftLeft_eq]
  have lt : a * 2^s ≤ 2^64 - 1 ↔ a * 2^s < 2^64 := by omega
  rw [lt, factor, Nat.mul_lt_mul_right p, ← Nat.div_lt_iff_lt_mul p, quot]

theorem joinWord_eq (a b : UInt64) (shift : UInt8) :
    let v := (a.toNat <<< shift.toNat) + b.toNat
    joinWord a b shift = if shift.toNat ≤ 64 ∧ b.toNat < 2^shift.toNat ∧ v < 2^64
      then some v.toUInt64 else none := by
  intro v
  unfold joinWord
  rw [ValueJoin.fields]
  dsimp only
  by_cases bound : shift.toNat ≤ 64
  · by_cases edge : shift.toNat = 64
    · have low := b.toNat_lt
      have z : a = 0 ↔ a.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
      simp only [v, edge, Nat.shiftLeft_eq, guard, Nat.le_refl, ↓reduceIte, bind, pure,
        Option.bind_some, low, true_and, z]
      by_cases az : a.toNat = 0
      · simp [az, low]
      · have big : ¬(a.toNat * 2^64 + b.toNat < 2^64) := by omega
        simp [az, big, failure]
    · have short : shift.toNat < 64 := by omega
      have count : shift.toUInt64.toNat % 64 = shift.toNat := by simp [Nat.mod_eq_of_lt short]
      have lo : b >>> shift.toUInt64 = 0 ↔ b.toNat < 2^shift.toNat := by
        rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, count, Nat.shiftRight_eq_div_pow]
        change _ / _ = 0 ↔ _
        simp [Nat.div_eq_zero_iff]
      have hi : a ≤ ((18446744073709551615 : UInt64) >>> shift.toUInt64) ↔
          a.toNat ≤ (2^64-1)/2^shift.toNat := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, count, Nat.shiftRight_eq_div_pow]; rfl
      simp only [guard, bound, edge, ↓reduceIte, bind, pure, Option.bind_some, true_and, lo, hi]
      by_cases low : b.toNat < 2^shift.toNat
      · simp only [fits (a := a.toNat) short low]
        by_cases cap : v < 2^64
        · have below : a.toNat <<< shift.toNat < 2^64 := by dsimp [v] at cap; omega
          have word : (a <<< shift.toUInt64 ||| b).toNat = v := by
            simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, count, Nat.mod_eq_of_lt below,
              ← Nat.shiftLeft_add_eq_or_of_lt low, v]
          simpa [low, cap, v, failure] using congrArg some (UInt64.toNat_inj.mp
            (word.trans (UInt64.toNat_ofNat_of_lt' cap).symm))
        · simp [low, v, cap, failure] at *
      · simp [low, failure]
  · simp [guard, bound, failure]

end RegScript.CSource.BaseValue
