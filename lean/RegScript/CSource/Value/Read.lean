import RegScript.CSource.Value.Inverse
import RegScript.Verifier.Source.Value
import RegScript.Verifier.Source.Hash
import RegScript.CValueJoinBits

namespace RegScript.CSource.WordRead
open ValueOperand RestrictedC.Verifier

def _root_.RegScript.RestrictedC.Verifier.Value.ReadSpec.run (p : Value.ReadSpec)
    (bytes : Bytes) : UInt64 :=
  bytes.foldl (fun x y => (x <<< p.shift.val.toUInt64) ||| y.toUInt64) p.seed

private def step (span acc : Tree → Bool) : Tree → Option (Fin 64)
  | .node "BinaryOperator =:uint64_t" [dst,.node "BinaryOperator |:uint64_t" [
      .node "BinaryOperator <<:uint64_t" [x,n],.node "ImplicitCastExpr IntegralCast:uint64_t" [byte]]] => do
    guard (acc dst && load "uint64_t" acc x && loaded "i" "size_t" (← byteAt span byte))
    readShift n
  | _ => none

private def fold (span acc : Tree → Bool) (init loop : Tree) : Option Value.ReadSpec := do
  let .node "ImplicitCastExpr IntegralCast:uint64_t" [n] := init | none
  return ⟨(← number n).toUInt64, ← step span acc (← counted (length span) loop)⟩

private def extract : Tree → Option Value.ReadSpec
  | .node "FunctionDecl static read_uint:uint64_t (RsSpan)" [
      .node "ParmVarDecl bytes:RsSpan" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl value:uint64_t" [init]],loop,.node "ReturnStmt" [out]]] => do
    guard (loaded "value" "uint64_t" out)
    fold (param "bytes" "RsSpan") (variableRef "value" "uint64_t") init loop
  | _ => none

private def output : Tree → Bool
  | .node "UnaryOperator *:uint64_t" [ptr] => load "uint64_t *" (param "value" "uint64_t *") ptr
  | _ => false

/-- The length test precedes even the initial store through the out pointer. -/
private def extractChecked : Tree → Option (Nat × Value.ReadSpec)
  | .node "FunctionDecl static read_integer:_Bool (RsSpan, uint64_t *)" [
      .node "ParmVarDecl data:RsSpan" [],.node "ParmVarDecl value:uint64_t *" [],.node "CompoundStmt" [
        check,.node "BinaryOperator =:uint64_t" [dst,init],loop,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    let .node "BinaryOperator >:int" [len,n] ← DirectoryLoop.reject check | none
    let span := param "data" "RsSpan"
    guard (length span len && output dst)
    return (← size n,← fold span output init loop)
  | _ => none

def integerHandler (spec : Nat × Value.ReadSpec) :=
  Hash.readIntegerHandler spec.1 spec.2.seed spec.2.shift

def checked := decodeHandler extractChecked integerHandler

theorem checked_iff (tree : Tree) (spec : Nat × Value.ReadSpec)
    (limit : readLiteral spec.1 = some spec.1)
    (seed : readLiteral spec.2.seed.toNat = some spec.2.seed.toNat)
    (shift : readLiteral spec.2.shift.val = some spec.2.shift.val) :
    checked tree = some spec ↔ tree = (integerHandler spec).tree false := by
  apply decodeHandler.exact_iff
  simp only [integerHandler,Hash.readIntegerHandler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    return (← readLiteral spec.1,
      ← (do return (⟨(← readLiteral spec.2.seed.toNat).toUInt64,
        ← readShift ((Expr.num spec.2.shift.val i).tree .ullong)⟩ : Value.ReadSpec)))) = _
  simp only [limit,seed,readShift_tree spec.2.shift shift,bind,pure,Option.bind_some,
    Nat.toUInt64,UInt64.ofNat_toNat]

def direct := decodeHandler extract Value.ReadSpec.handler

theorem decode_iff (tree : Tree) (spec : Value.ReadSpec)
    (shift : readLiteral spec.shift.val = some spec.shift.val)
    (seed : readLiteral spec.seed.toNat = some spec.seed.toNat) :
    direct tree = some spec ↔ tree = spec.handler.tree false := by
  apply decodeHandler.exact_iff
  simp only [Value.ReadSpec.handler,Program.tree,
    show (w64.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    return (⟨(← readLiteral spec.seed.toNat).toUInt64,
      ← readShift ((Expr.num spec.shift.val i).tree .ullong)⟩ : Value.ReadSpec)) = _
  simp only [seed,readShift_tree spec.shift shift,bind,pure,Option.bind_some,
    Nat.toUInt64,UInt64.ofNat_toNat]

theorem direct_ok : (direct Value.importedReadUint).isSome = true := by
  rw [Value.read_uint_source]
  rfl

theorem checked_ok : (checked Hash.importedReadInteger).isSome = true := by rfl

def value := (direct Value.importedReadUint).get direct_ok
def integer := (checked Hash.importedReadInteger).get checked_ok

theorem integer_emitted : integerHandler integer = Hash.readInteger := by rfl

theorem emitted : value.handler = Value.readUint := by rfl

theorem round_trip : direct (Value.readUint.tree false) = some value ∧
    checked (Hash.readInteger.tree false) = some integer := by
  rw [← Value.read_uint_source, ← Hash.read_integer_source]
  exact ⟨(Option.some_get direct_ok).symm,(Option.some_get checked_ok).symm⟩

theorem shared : integer = (8,value) := by rfl
theorem byte_step : value = ⟨0,8⟩ := by rfl

end RegScript.CSource.WordRead

namespace RegScript.CSource.BaseValue
open VM

def readUint (bs : Bytes) : UInt64 := WordRead.value.run bs

theorem readUint_eq (bs : Bytes) (short : bs.length ≤ 8) :
    (readUint bs).toNat = unsigned bs := by
  have step (w : UInt64) (b : UInt8) : (w <<< (8 : UInt64)) ||| b.toUInt64 = w * 256 + b.toUInt64 := by
    have low : b.toNat < 2^8 := b.toNat_lt
    have small : b.toNat < 2^64 := by omega
    have packed := congrArg (fun n => n % 2^64) (Nat.shiftLeft_add_eq_or_of_lt low w.toNat)
    simp only [Nat.or_mod_two_pow, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq] at packed
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.shiftLeft_eq, Nat.mod_add_mod] using packed.symm
  simpa only [readUint, WordRead.byte_step, RestrictedC.Verifier.Value.ReadSpec.run,
      show (8 : Fin 64).val.toUInt64 = 8 from rfl, step, readWord]
    using readWord_correct bs short

end RegScript.CSource.BaseValue
