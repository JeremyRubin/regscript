import RegScript.Verifier.Source.Hash
import RegScript.CSource.Hash.Vector
import RegScript.CSource.Hash.Rounds

namespace RegScript.CSource.HashChain
open ValueOperand HashOperand RestrictedC.Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private def state := loaded "state" "RsSpan"
private def first := loaded "start" "uint64_t"
private def width := loaded "width" "unsigned int"
private def rounds := loaded "rounds" "unsigned int"
private def pre := loaded "prefix" "size_t"

private def input : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
        .node "BinaryOperator ||:int" [s,a],b],w],
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(RsSpan, uint64_t *)"
          [.node "DeclRefExpr FunctionDecl read_integer:_Bool (RsSpan, uint64_t *)" []],span,
        .node "UnaryOperator &:uint64_t *" [index]]]],parts] =>
    operand "state" s && operand "start_bytes" a && readByte "end" b && readByte "widths" w &&
    loaded "start_bytes" "RsSpan" span && variableRef "start" "uint64_t" index && segments parts
  | _ => false

def unpack (op : String) : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "BinaryOperator +:int" [
      .node "IntegerLiteral 1:int" [],.node tag [x,n]]] => do
    guard (tag == "BinaryOperator " ++ op ++ ":int" && promoted "widths" x)
    amount n
  | _ => none

private def bytes : Tree → Bool
  | .node "BinaryOperator +:size_t" [.node "BinaryOperator +:size_t" [p,w],n] =>
    pre p && asSize "width" w && asSize "size" n
  | _ => false

private def limits : Tree → Option (Nat × Nat)
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [.node "BinaryOperator >:int" [c,a],
        .node "BinaryOperator >:int" [n,b]],
      .node "BinaryOperator !=:int" [len,size]],
      .node "BinaryOperator >:int" [start,.node "ImplicitCastExpr IntegralCast:uint64_t" [stop]]] => do
    guard (HashVector.count c && bytes n && length (variableRef "state" "RsSpan") len &&
      asSize "size" size && first start && loaded "end" "uint8_t" stop)
    return (← literalSize a,← literalSize b)
  | _ => none

private def narrowed : Tree → Bool
  | .node "CStyleCastExpr IntegralCast:unsigned int" [x] => first x
  | _ => false

/-- All three words have type unsigned after the C conversions. Keep
their sources so a permutation changes the recovered operation. -/
inductive Word where
  | start | stop | width

private def word (e : Tree) : Option Word :=
  if narrowed e then some .start
  else if widened "end" e then some .stop
  else if width e then some .width
  else none

private def difference : Tree → Option (Word × Word)
  | .node "BinaryOperator -:unsigned int" [x,y] => do return (← word x,← word y)
  | _ => none

private def cost (fn : String) : Tree → Bool
  | .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, size_t, unsigned int, unsigned int, unsigned int)"
        [.node decl []],p,c,w,s,n] =>
    decl == "DeclRefExpr FunctionDecl " ++ fn ++
      ":size_t (size_t, size_t, unsigned int, unsigned int, unsigned int)" &&
    pre p && HashVector.count c && width w && loaded "size" "unsigned int" s && rounds n
  | _ => false

private def pricing : Tree → Bool
  | .node "ConditionalOperator:size_t" [
      .node "ImplicitCastExpr LValueToRValue:Deques *" [.node "MemberExpr ->deques:Deques *" [m]],a,b] =>
    DirectoryLoop.machine m && cost "declared_chain_work" a && cost "chain_work" b
  | _ => false

private def zeroRounds : Tree → Bool
  | .node "IfStmt" [.node "UnaryOperator !:int" [r],.node "ReturnStmt" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, unsigned int, RsSpan)"
        [.node "DeclRefExpr FunctionDecl rs_write_value:_Bool (Machine *, unsigned int, RsSpan)" []],m,dst,s]]] =>
    rounds r && DirectoryLoop.machine m && destination dst && state s
  | _ => false

private def verifier : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:const RsVerifier *" [
      .node "MemberExpr ->v:const RsVerifier *" [m]] => DirectoryLoop.machine m
  | _ => false

private def callback : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:_Bool (*)(void *, const RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"
      [.node "MemberExpr ->chain:_Bool (*const)(void *, const RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)" [v]] =>
    verifier v
  | _ => false

abbrev Arguments := Word × Word × Word

private def arguments : List Tree → Option Arguments
  | [c,s,x,y,z,out] => do
    guard (HashVector.count c && state s && array "out" 32 out)
    return (← word x,← word y,← word z)
  | _ => none

/-- The callback borrows a const table. Only the fallback can modify
the spare slots. Recover their argument lists independently. -/
private def execute : Tree → Option (Arguments × Arguments)
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "ConditionalOperator:int" [
      ptr,.node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" (fn ::
        .node "ImplicitCastExpr LValueToRValue:void *" [.node "MemberExpr ->user:void *const" [v]] ::
        .node "ImplicitCastExpr NoOp:const RsSpan *" [parts] :: args)],
      .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" (
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"
          [.node "DeclRefExpr FunctionDecl digest_chain:_Bool (Machine *, RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)" []] ::
        m :: p :: rest)]]] =>
    do
      guard (callback ptr && callback fn && verifier v && table parts && DirectoryLoop.machine m && table p)
      return (← arguments args,← arguments rest)
  | _ => none

private def tally : Tree → Option Unit
  | .node "BinaryOperator *:size_t" [r,call] => do
    guard (asSize "rounds" r && bytes (← blocks call))
  | _ => none

structure Rules where
  shift : Nat
  mask : Nat
  parts : Nat
  capacity : Nat
  subtract : Word × Word
  accelerated : Arguments
  portable : Arguments

def decode (tree : Tree) : Option Rules := do
  let [.node "DeclStmt" [.node "VarDecl state:RsSpan" [],.node "VarDecl start_bytes:RsSpan" [],
         .node "VarDecl parts:RsSpan[64]" []],
       .node "DeclStmt" [.node "VarDecl end:uint8_t" [],.node "VarDecl widths:uint8_t" [],
         .node "VarDecl out:uint8_t[32]" []],
       .node "DeclStmt" [.node "VarDecl start:uint64_t" []],.node "DeclStmt" [.node "VarDecl count:size_t" []],
       read,.node "DeclStmt" [.node "VarDecl width:unsigned int" [w],.node "VarDecl size:unsigned int" [s]],
       .node "DeclStmt" [.node "VarDecl prefix:size_t" [len]],check,
       .node "DeclStmt" [.node "VarDecl rounds:unsigned int" [n]],
       .node "DeclStmt" [.node "VarDecl work:size_t" [price]],pay,empty,
       .node "DeclStmt" [.node "VarDecl ok:_Bool" [run]],done,calls,work,.node "ReturnStmt" [write]] ←
    handler "chain" tree | none
  guard (input (← DirectoryLoop.reject read) && HashVector.measure len && pricing price)
  let (parts,capacity) ← limits (← DirectoryLoop.reject check)
  guard (loaded "work" "size_t" (← failedDebit (← DirectoryLoop.reject pay)) && zeroRounds empty)
  let (accelerated,portable) ← execute run
  let .node "UnaryOperator !:int" [ok] ← DirectoryLoop.reject done | none
  guard (loaded "ok" "_Bool" ok && rounds (← addCalls calls) && asSize "size" (← writeSpan (array "out" 32) write))
  tally (← addBlocks work)
  return ⟨← unpack ">>" w,← unpack "&" s,parts,capacity,← difference n,accelerated,portable⟩

theorem decoded : (decode Hash.importedChain).isSome = true := by rfl
def rules := (decode Hash.importedChain).get decoded

theorem round_trip : decode (Hash.chain.tree false) = some rules := by
  rw [← Hash.chain_source]
  exact (Option.some_get decoded).symm

theorem layout : rules =
    ⟨5,31,62,1024,(.stop,.start),(.start,.stop,.width),(.start,.stop,.width)⟩ := by rfl

def counterWidth (packed : Nat) := 1 + (packed >>> rules.shift)
def nodeSize (packed : Nat) := 1 + (packed &&& rules.mask)

theorem counter_eq (packed : Nat) : counterWidth packed = 1 + packed / 32 := by
  simp [counterWidth, layout, Nat.shiftRight_eq_div_pow]

theorem size_eq (packed : Nat) : nodeSize packed = 1 + packed % 32 := by
  rw [nodeSize, layout]
  change 1 + (packed &&& (2^5-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem scratch (packed : UInt8) {count : Nat} (room : count ≤ rules.parts) :
    let w := counterWidth packed.toNat
    let n := nodeSize packed.toNat
    count + ChainRound.rules.appended ≤ 64 ∧ w - ChainRound.rules.fromEnd < 8 ∧ 1 ≤ n ∧ n ≤ 32 := by
  have := packed.toNat_lt
  rw [counter_eq, size_eq]
  have exactLayout := ChainRound.bounds (width := 1 + packed.toNat / 32) room (by omega) (by omega)
  exact ⟨exactLayout.2.2.1, exactLayout.2.2.2.2.2, by omega, by omega⟩

end RegScript.CSource.HashChain
