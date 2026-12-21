import RegScript.CSource.Value.Inverse
import RegScript.CSource.Hash.Operands
import RegScript.Verifier.Source.Hash
import RegScript.Model

namespace RegScript.CSource.ChainRound
open ValueOperand HashOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def parts := load "RsSpan *" (param "parts" "RsSpan *")
private def count := load "size_t" (param "count" "size_t")
private def width := load "unsigned int" (param "width" "unsigned int")
private def state := param "state" "RsSpan"
private def out := load "uint8_t *" (param "out" "uint8_t *")

private def entry : Tree → Option Tree
  | .node "ArraySubscriptExpr:RsSpan" [p,i] => do
    guard (parts p)
    return i
  | _ => none

private def extra : Tree → Option Nat
  | .node "BinaryOperator +:size_t" [c,n] => do
    guard (count c)
    literalSize n
  | _ => none

private def setCounter (t : Tree) : Option Unit := do
  let (dst,.node "ImplicitCastExpr IntegralCast:size_t" [w]) ← assignSpan (array "counter" 8) t | none
  guard (width w && count (← entry dst))

private def setState : Tree → Option Nat
  | .node "BinaryOperator =:RsSpan" [dst,src] => do
    guard (load "RsSpan" state src)
    extra (← entry dst)
  | _ => none

private def update : Tree → Option Nat
  | .node "BinaryOperator =:uint8_t" [
      .node "ArraySubscriptExpr:uint8_t" [ptr,.node "BinaryOperator -:unsigned int" [
        w,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]]],
      .node "CStyleCastExpr IntegralCast:uint8_t" [j]] => do
    guard (array "counter" 8 ptr && width w && loaded "j" "unsigned int" j)
    amount n
  | _ => none

private def loop : Tree → Option (Nat × Nat × Nat)
  | .node "ForStmt" [.node "DeclStmt" [.node "VarDecl j:unsigned int" [first]],.node "Empty" [],
      .node "BinaryOperator <:int" [j,last],
      .node "UnaryOperator ++:unsigned int" [.node "DeclRefExpr VarDecl j:unsigned int" []],
      .node "CompoundStmt" [store,call,save,install]] => do
    guard (load "unsigned int" (param "start" "unsigned int") first && loaded "j" "unsigned int" j &&
      load "unsigned int" (param "end" "unsigned int") last)
    let n ← digest sha256 parts (array "next" 32) (← DirectoryLoop.reject call)
    let len ← copy out (array "next" 32) save
    let (dst,size) ← assignSpan out install
    guard (length state len && length state size)
    return (← update store,← extra n,← extra (← entry dst))
  | _ => none

structure Rules where
  initial : UInt8
  firstState : Nat
  fromEnd : Nat
  appended : Nat
  nextState : Nat

/-- The explicit first byte and the implicit array filler have different
positions in Clang. The other seven bytes must all start at zero. -/
private def extract : Tree → Option Rules
  | .node "FunctionDecl static digest_chain:_Bool (Machine *, RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl parts:RsSpan *" [],
      .node "ParmVarDecl count:size_t" [],.node "ParmVarDecl state:RsSpan" [],
      .node "ParmVarDecl start:unsigned int" [],.node "ParmVarDecl end:unsigned int" [],
      .node "ParmVarDecl width:unsigned int" [],.node "ParmVarDecl out:uint8_t *" [],
      .node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl counter:uint8_t[8]" [.node "InitListExpr:uint8_t[8]" [
          .node "ArrayFiller" [.node "ImplicitValueInitExpr:uint8_t" [],
            .node "ImplicitCastExpr IntegralCast:uint8_t" [n]]]],.node "VarDecl next:uint8_t[32]" []],
        counter,init,run,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    setCounter counter
    let (index,added,slot) ← loop run
    return ⟨(← number n).toUInt8,← setState init,index,added,slot⟩
  | _ => none

def Rules.handler (p : Rules) :=
  Hash.digestChainHandler p.initial p.firstState p.fromEnd p.appended p.nextState

def decode := decodeHandler extract Rules.handler

def literal (n : Nat) := amount ((Expr.num n i).tree .ullong)

theorem decode_iff (tree : Tree) (p : Rules)
    (seed : readLiteral p.initial.toNat = some p.initial.toNat)
    (original : literal p.firstState = some p.firstState)
    (index : literal p.fromEnd = some p.fromEnd)
    (count : literal p.appended = some p.appended)
    (output : literal p.nextState = some p.nextState) :
    decode tree = some p ↔ tree = p.handler.tree false := by
  apply decodeHandler.exact_iff
  simp only [Rules.handler,Hash.digestChainHandler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    let (k,n,j) ← (do return (← literal p.fromEnd,← literal p.appended,← literal p.nextState))
    return (⟨(← readLiteral p.initial.toNat).toUInt8,← literal p.firstState,k,n,j⟩ : Rules)) = _
  simp only [index,count,output,original,seed,bind,pure,Option.bind_some,Nat.toUInt8,UInt8.ofNat_toNat]

theorem decoded : (decode Hash.importedDigestChain).isSome = true := by rfl
def rules := (decode Hash.importedDigestChain).get decoded

theorem emitted : rules.handler = Hash.digestChain := by rfl

theorem round_trip : decode (Hash.digestChain.tree false) = some rules := by
  rw [← Hash.digest_chain_source]
  exact (Option.some_get decoded).symm

theorem layout : rules = ⟨0,1,1,2,1⟩ := by rfl

theorem bounds {count width : Nat} (room : count ≤ 62) (lo : 1 ≤ width) (hi : width ≤ 8) :
    count < 64 ∧ count + rules.firstState < 64 ∧ count + rules.appended ≤ 64 ∧
    count + rules.nextState = count + rules.firstState ∧ rules.fromEnd ≤ width ∧
    width - rules.fromEnd < 8 := by
  rw [layout]
  dsimp only
  omega

def counter (width j : Nat) : Bytes :=
  ((rules.initial :: List.replicate 7 0).take (width - rules.fromEnd)) ++ [j.toUInt8]

theorem counter_eq (width j : Nat) (hi : width ≤ 8) :
    counter width j = List.replicate (width-1) 0 ++ [j.toUInt8] := by
  rw [counter, layout]
  change (List.replicate 8 (0 : UInt8)).take (width-1) ++ _ = _
  rw [List.take_replicate, Nat.min_eq_left (by omega : width-1 ≤ 8)]

end RegScript.CSource.ChainRound
