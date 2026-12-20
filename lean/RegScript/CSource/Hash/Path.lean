import RegScript.CSource.Hash.PathInput
import RegScript.Verifier.Source.Hash

namespace RegScript.CSource.HashPath
open ValueOperand HashOperand RestrictedC.Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def parts : Tree → Bool
  | .node "ImplicitCastExpr ArrayToPointerDecay:RsSpan *" [p] => variableRef "parts" "RsSpan[5]" p
  | _ => false

private def fixed (name : String) : Tree → Bool
  | .node "InitListExpr:RsSpan" [.node "ImplicitCastExpr NoOp:const uint8_t *" [a],w] =>
    array name 8 a && asSize "width" w
  | _ => false

private def node := loaded "node" "RsSpan"

private def layout : Tree → Bool
  | .node "InitListExpr:RsSpan[5]" [p,h,a,n,.node "InitListExpr:RsSpan" [
      .node "ImplicitCastExpr NullToPointer:const uint8_t *" [
        .node "CStyleCastExpr NullToPointer:void *" [.node "IntegerLiteral 0:int" []]],
      .node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 0:int" []]]] =>
    loaded "prefix" "RsSpan" p && fixed "height_bytes" h && fixed "address" a && node n
  | _ => false

private def put : Tree → Bool
  | .node "CallExpr:void" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void (*)(uint8_t *, size_t, uint64_t)"
        [.node "DeclRefExpr FunctionDecl put_be:void (uint8_t *, size_t, uint64_t)" []],a,w,i] =>
    array "address" 8 a && asSize "width" w && loaded "index" "uint64_t" i
  | _ => false

/-- Both rounds write the address first, hash the indicated prefix of
parts, then copy just the requested bytes into the next input node. -/
private def finish (addr call save install : Tree) : Option Nat := do
  guard (put addr)
  let n ← digest sha256 parts (array "out" 32) (← DirectoryLoop.reject call)
  let .node "ImplicitCastExpr IntegralCast:unsigned long" [k] ←
    copy (array "current" 32) (array "out" 32) save | none
  let (dst,len) ← assignSpan (array "current" 32) install
  guard (uint "size" k && variableRef "node" "RsSpan" dst && asSize "size" len)
  literalSize n

private def leaf : Tree → Option Nat
  | .node "IfStmt" [flag,.node "CompoundStmt" [a,b,c,d]] => do
    guard (uint "leaf" flag)
    finish a b c d
  | _ => none

private def sibling : Tree → Option Nat
  | .node "InitListExpr:RsSpan" [.node "BinaryOperator +:const uint8_t *" [p,
      .node "BinaryOperator *:unsigned int" [.node "BinaryOperator -:unsigned int" [h,k],n]],len] => do
    guard (data (variableRef "siblings" "RsSpan") p && uint "h" h && uint "size" n && asSize "size" len)
    unsignedLiteral k
  | _ => none

private def parity : Tree → Bool
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator !=:int" [
      .node "BinaryOperator &:uint64_t" [i,.node "ImplicitCastExpr IntegralCast:uint64_t" [
        .node "IntegerLiteral 1:unsigned int" []]],
      .node "ImplicitCastExpr IntegralCast:uint64_t" [.node "IntegerLiteral 0:int" []]]] =>
    loaded "index" "uint64_t" i
  | _ => false

private def child (name : String) : Tree → Option Bool
  | .node "BinaryOperator =:RsSpan" [.node "ArraySubscriptExpr:RsSpan" [p,.node idx []],
      .node "ConditionalOperator:RsSpan" [.node "ImplicitCastExpr IntegralCast:int" [test],a,b]] => do
    guard (parts p && idx == "IntegerLiteral " ++ name ++ ":int" && loaded "right" "_Bool" test)
    let sib := loaded "sibling" "RsSpan"
    if sib a && node b then return true
    guard (node a && sib b)
    return false
  | _ => none

private def shift : Tree → Option Nat
  | .node "CompoundAssignOperator >>=:uint64_t" [i,n] => do
    guard (variableRef "index" "uint64_t" i)
    amount n
  | _ => none

private def height : Tree → Option Nat
  | .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [a,
      .node "BinaryOperator -:unsigned int" [w,k]],.node "CStyleCastExpr IntegralCast:uint8_t" [h]] => do
    guard (array "height_bytes" 8 a && uint "width" w && uint "h" h)
    unsignedLiteral k
  | _ => none

private def loop : Tree → Option PathSpec.Loop
  | .node "ForStmt" [.node "DeclStmt" [.node "VarDecl h:unsigned int" [start]],.node "Empty" [],
      .node "BinaryOperator <=:int" [h,depth],.node "UnaryOperator ++:unsigned int" [counter],
      .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl sibling:RsSpan" [s]],
        .node "DeclStmt" [.node "VarDecl right:_Bool" [test]],l,r,next,store,a,b,c,d]] => do
    guard (uint "h" h && uint "depth" depth && variableRef "h" "unsigned int" counter && parity test)
    return ⟨← unsignedLiteral start,← sibling s,← child "3" l,← child "4" r,← shift next,
      ← height store,← finish a b c d⟩
  | _ => none

private def write : Tree → Bool
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, unsigned int, RsSpan)"
        [.node "DeclRefExpr FunctionDecl rs_write_value:_Bool (Machine *, unsigned int, RsSpan)" []],m,dst,v] =>
    DirectoryLoop.machine m && destination dst && node v
  | _ => false

private def extract (tree : Tree) : Option (WordABI × PathSpec) := do
  let (abi,input,body) ← admission (← handler "path" tree)
  let [.node "DeclStmt" [.node "VarDecl height_bytes:uint8_t[8]" [.node "InitListExpr:uint8_t[8]" [
          .node "ArrayFiller" [.node "ImplicitValueInitExpr:uint8_t" [],
            .node "ImplicitCastExpr IntegralCast:uint8_t" [init]]]],.node "VarDecl address:uint8_t[8]" [],
          .node "VarDecl out:uint8_t[32]" [],.node "VarDecl current:uint8_t[32]" []],
       .node "DeclStmt" [.node "VarDecl parts:RsSpan[5]" [table]],
       first,run,calls,work,.node "ReturnStmt" [out]] := body | none
  let .node "BinaryOperator +:unsigned int" [d,f] ← addCalls calls | none
  guard (layout table && uint "depth" d && uint "leaf" f && logical (← addBlocks work) && write out)
  return (abi,⟨input,(← number init).toUInt8,← leaf first,← loop run⟩)

/-- Preserve the spelling chosen for UINT64_MAX. Both the literal
and its shift must use the ABI recovered from the index check. -/
def decode (tree : Tree) :=
  (extract tree).filter fun (abi,p) => tree.same ((Hash.pathHandler p).tree false abi)

theorem rebuild {tree : Tree} {abi : WordABI} {p : PathSpec}
    (ok : decode tree = some (abi,p)) : tree = (Hash.pathHandler p).tree false abi :=
  (Tree.same_iff _ _).mp (Option.filter_eq_some_iff.mp ok).2

theorem decoded : (decode Hash.importedPath).isSome = true := by
  obtain ⟨abi,source⟩ := Hash.path_source
  rw [source]
  cases abi <;> rfl

def program := (decode Hash.importedPath).get decoded
def rules := program.2

theorem emitted : Hash.pathHandler rules = Hash.path := by rfl

theorem round_trip (abi : WordABI) : decode (Hash.path.tree false abi) = some (abi,rules) := by
  cases abi <;> rfl

theorem decode_iff (tree : Tree) (abi : WordABI) :
    decode tree = some (abi,rules) ↔ tree = Hash.path.tree false abi := by
  refine ⟨fun hit => ?_,fun eq => eq.symm ▸ round_trip abi⟩
  rw [rebuild hit,emitted]

theorem inputs : rules.input = ⟨5,31,127,7,(8,8),255,(2,2),1024⟩ := by rfl
theorem first : rules.initial = 0 ∧ rules.leafCount = 4 := ⟨rfl,rfl⟩
theorem rounds : rules.loop = ⟨1,1,true,false,1,1,5⟩ := by rfl

end RegScript.CSource.HashPath
