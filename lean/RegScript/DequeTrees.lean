import RegScript.CSourceTree
import RegScript.DequePrograms

namespace RegScript.RestrictedC
open CSource (Tree)

/-! Typed Clang syntax for the arena. All references include storage, type
and conversion information. -/
namespace MemoryTree

def u := "unsigned int"
def byte := "uint8_t"
def word := "uint32_t"
def wide := "uint64_t"
def boolean := "_Bool"
def size := "size_t"
def span := "RsSpan"
def ptr := "uint8_t *"
def cptr := "const uint8_t *"
def dTy := "Deques *"
def bTy := "DequeBank *"
def machineTy := "Machine *"
def outTy := "RsSpan *"
def ro (ty : String) := "const " ++ ty
def lit (n : Nat) : Tree := .node s!"IntegerLiteral {n}:int" []
def ulit (n : Nat) : Tree := .node s!"IntegerLiteral {n}:unsigned int" []
def asTy (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr IntegralCast:{ty}" [x]
def cCast (ty : String) (x : Tree) : Tree := .node s!"CStyleCastExpr IntegralCast:{ty}" [x]
def qual (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr NoOp:const {ty}" [x]
def load (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr LValueToRValue:{ty}" [x]
def parm (name ty : String) : Tree := .node s!"DeclRefExpr ParmVarDecl {name}:{ty}" []
def arg (name ty : String) : Tree := load ty (parm name ty)
def refVar (name ty : String) : Tree := .node s!"DeclRefExpr VarDecl {name}:{ty}" []
def var (name ty : String) : Tree := load ty (refVar name ty)
def field (x : Tree) (name ty : String) : Tree := .node s!"MemberExpr {name}:{ty}" [x]
def getField (x : Tree) (name ty : String) := load ty (field x name ty)
def getConst (x : Tree) (name ty : String) := load ty (field x name (ro ty))
def un (op ty : String) (a : Tree) : Tree := .node s!"UnaryOperator {op}:{ty}" [a]
def neg (x : Tree) := un "!" "int" x
def bin (op ty : String) (a b : Tree) : Tree := .node s!"BinaryOperator {op}:{ty}" [a,b]
def cmp (op : String) := bin op "int"
def decl (name ty : String) (x : Tree) : Tree := .node "DeclStmt" [.node s!"VarDecl {name}:{ty}" [x]]
def ret (x : Tree) : Tree := .node "ReturnStmt" [x]
def test (cond yes : Tree) : Tree := .node "IfStmt" [cond,yes]
def truth (x : Tree) : Tree := .node "ImplicitCastExpr IntegralToBoolean:_Bool" [x]
def no := ret (truth (lit 0))
def yes := ret (truth (lit 1))
def subscript (ty : String) (a i : Tree) : Tree := .node s!"ArraySubscriptExpr:{ty}" [a,i]
def signature (result : String) (args : List String) (fp : Bool) :=
  result ++ (if result == "uint8_t *" || result == "void *" then "" else " ") ++ (if fp then "(*)" else "") ++
    "(" ++ String.intercalate ", " args ++ ")"
def call (name result : String) (args : List String) (values : List Tree) : Tree :=
  .node s!"CallExpr:{result}" (.node s!"ImplicitCastExpr FunctionToPointerDecay:{signature result args true}"
    [.node s!"DeclRefExpr FunctionDecl {name}:{signature result args false}" []] :: values)
def fn (name result : String) (params : List (String × String)) (body : List Tree) : Tree :=
  .node s!"FunctionDecl {name}:{signature result (params.map Prod.snd) false}"
    ((params.map fun (n,t) => .node s!"ParmVarDecl {n}:{t}" []) ++ [.node "CompoundStmt" body])
def machine := arg "m" machineTy
def out := arg "out" outTy
def bankArg := arg "bank" (ro bTy)
def deques := getField machine "->deques" dTy
def bankAt (d id : Tree) (isConst := false) :=
  let ty := if isConst then "const DequeBank" else "DequeBank"
  subscript ty (.node s!"ImplicitCastExpr ArrayToPointerDecay:{ty} *" [
    field d "->banks" (ty ++ "[64]")]) id
def charge (length : Tree) (unit : Nat) :=
  call "debit" boolean [machineTy,size] [machine,
    call "units" size [size,size] [length, asTy size (lit unit)]]

end MemoryTree
open MemoryTree

def IndexExpr.tree : IndexExpr → Tree
  | .first => getConst bankArg "->first" word
  | .forward => arg "forward" word
  | .index => var "index" word
  | .capacity => getConst bankArg "->capacity" word
  | .add a b => bin "+" word a.tree b.tree
  | .sub a b => bin "-" word a.tree b.tree
  | .ifLt a b y n => .node "ConditionalOperator:uint32_t" [cmp "<" a.tree b.tree, y.tree, n.tree]

def IndexProgram.tree (p : IndexProgram) : Tree :=
  fn "static deque_index" word [("bank",ro bTy), ("forward",word)]
    [decl "index" word p.init.tree, ret p.result.tree]

private def slotArgs := [("d",ro dTy), ("bank",ro bTy), ("forward",word)]
private def arena := load ptr (field (arg "d" (ro dTy)) "->arena" "uint8_t *const")

def OffsetExpr.tree : OffsetExpr → Tree
  | .offset => bin "+" ptr arena (getConst bankArg "->offset" word)
  | .index => call "deque_index" word [ro bTy,word] [bankArg,arg "forward" word]
  | .stride => getConst bankArg "->stride" u
  | .add a b => bin "+" ptr a.tree b.tree
  | .mul a b => bin "*" u a.tree b.tree

def slotTree (e : OffsetExpr) : Tree := fn "static deque_slot" ptr slotArgs [ret e.tree]

private def mkSpan (data length : Tree) :=
  load span (.node "CompoundLiteralExpr:RsSpan" [.node "InitListExpr:RsSpan" [data, length]])

private def widen (size32 : Bool) (x : Tree) := if size32 then x else asTy size x

def SlotCodec.valueTree (p : SlotCodec) (size32 : Bool) : Tree :=
  let slot := var "slot" cptr
  let get := fun n => cCast u (load byte (subscript (ro byte) slot (lit n)))
  let width := getConst bankArg "->width" u
  let lengths := load "uint16_t *" (field (arg "d" (ro dTy)) "->default_lengths" "uint16_t *const")
  let entry := subscript "uint16_t" lengths OffsetExpr.index.tree
  fn "static deque_value" span slotArgs [
    decl "slot" cptr (qual ptr (call "deque_slot" ptr [ro dTy,ro bTy,word]
      [arg "d" (ro dTy),bankArg,arg "forward" word])),
    test lengths (ret (mkSpan slot (asTy size (load "uint16_t" entry)))),
    test (cmp "==" (getConst bankArg "->stride" u) width) (ret (mkSpan slot (widen size32 width))),
    decl "size" size (widen size32 (bin "|" u (get p.lo) (bin "<<" u (get p.hi) (lit p.bits)))),
    ret (mkSpan (bin "+" cptr slot (lit p.header)) (var "size" size))]

inductive SizeName where | native | uint | ulong

def SizeName.spelling : SizeName → String
  | .native => size | .uint => u | .ulong => "unsigned long"

/-- One size_t width must explain the conversions in both functions
and the size argument to memmove. -/
def SizeName.targets : List (Bool × SizeName) :=
  [(false,.native),(false,.ulong),(true,.native),(true,.uint)]

def MemoryTree.moveBytes (name : SizeName) (dst src len : Tree) :=
  call "memmove" "void *" ["void *","const void *",name.spelling] [
    .node "ImplicitCastExpr BitCast:void *" [dst], .node "ImplicitCastExpr BitCast:const void *" [src], len]

def SlotCodec.storeTree (p : SlotCodec) (size32 : Bool) (name : SizeName) : Tree :=
  let bank := arg "bank" bTy
  let width := getField bank "->width" u
  let len := getField (parm "value" span) ".len" size
  let fixed := var "fixed" boolean
  let slot := var "slot" ptr
  let store := fun n x => bin "=" byte (subscript byte slot (lit n)) (cCast byte x)
  let lengths := getField (arg "d" dTy) "->default_lengths" "uint16_t *"
  let index := call "deque_index" word [ro bTy,word] [qual bTy bank,arg "forward" word]
  let entry := subscript "uint16_t" lengths index
  fn "static deque_store" boolean [("d",dTy), ("bank",bTy), ("forward",word), ("value",span)] [
    decl "fixed" boolean (truth (cmp "&&" (neg lengths) (cmp "==" (getField bank "->stride" u) width))),
    test (cmp "||" (cmp ">" len (widen size32 width)) (cmp "&&" (asTy "int" fixed)
      (cmp "!=" len (widen size32 width)))) no,
    decl "slot" ptr (call "deque_slot" ptr [ro dTy,ro bTy,word] [
      qual dTy (arg "d" dTy), qual bTy bank, arg "forward" word]),
    .node "IfStmt" [lengths, .node "CompoundStmt" [bin "=" "uint16_t" entry (cCast "uint16_t" len)],
      test (neg fixed) (.node "CompoundStmt" [
        store p.lo len, store p.hi (bin ">>" size len (lit p.bits)),
        .node "CompoundAssignOperator +=:uint8_t *" [refVar "slot" ptr, lit p.header]])],
    test len (moveBytes name slot (getField (parm "value" span) ".data" cptr) len), yes]

private def RingPosition.tree (count : Tree) : RingPosition → Tree
  | .oldest n => asTy word (lit n)
  | .newest n => bin "-" word count (asTy word (lit n))
  | .age n => bin "-" word (bin "-" word count (asTy word (lit n))) (cCast word (arg "age" wide))
  | .append => count

private def d := arg "d" dTy
private def bid := arg "id" u
private def bank := var "bank" bTy
private def count := getField bank "->count" word
private def capacity := getField bank "->capacity" word
private def missing := cmp ">=" bid (getField d "->count" u)
private def selectBank := decl "bank" bTy (un "&" bTy (bankAt d bid))
private def advanceTree (step : Nat) := bin "=" word (field bank "->first" word)
  (call "deque_index" word [ro bTy,word] [qual bTy bank,asTy word (lit step)])

def RingProgram.pushTree (p : RingProgram) : Tree :=
  let store := call "deque_store" boolean [dTy,bTy,word,span] [d,bank,p.push.tree count,arg "value" span]
  fn "static deque_push" boolean [("d",dTy), ("id",u), ("value",span), ("overwrite",boolean)] [
    test missing no, selectBank,
    test (cmp "||" (cmp "&&" (neg (arg "overwrite" boolean)) (cmp "==" count capacity))
      (neg store)) no,
    .node "IfStmt" [cmp "<" count capacity, un "++" word (field bank "->count" word), advanceTree p.step],
    yes]

private def putValue (ds b index : Tree) :=
  bin "=" span (un "*" span out) (call "deque_value" span [ro dTy,ro bTy,word] [ds,b,index])

def RingProgram.popTree (p : RingProgram) : Tree :=
  let front := arg "oldest" boolean
  fn "static deque_pop" boolean [("d",dTy), ("id",u), ("oldest",boolean), ("out",outTy)] [
    test (cmp "||" missing (neg (getField (bankAt d bid) ".count" word))) no,
    selectBank, putValue (qual dTy d) (qual bTy bank)
      (.node "ConditionalOperator:uint32_t" [asTy "int" front,p.front.tree count,p.back.tree count]),
    test front (advanceTree p.step), un "--" word (field bank "->count" word), yes]

def RingProgram.peekTree (p : RingProgram) : Tree :=
  let ds := arg "d" (ro dTy)
  let b := bankAt ds bid true
  let ptrBank := var "bank" (ro bTy)
  fn "rs_deque_peek" boolean [("d",ro dTy), ("id",u), ("age",wide), ("out",outTy)] [
    test (cmp "||" (cmp ">=" bid (getConst ds "->count" u))
      (cmp ">=" (arg "age" wide) (asTy wide (getConst b ".count" word)))) no,
    decl "bank" (ro bTy) (un "&" (ro bTy) b),
    putValue ds ptrBank (p.peek.tree (getConst ptrBank "->count" word)), yes]

private def BankRead.expr : BankRead → Tree
  | .peek => call "rs_deque_peek" boolean [ro dTy,u,wide,outTy] [qual dTy deques,bid,arg "age" wide,out]
  | .charge prior n => truth (cmp "&&" (asTy "int" prior.expr)
      (asTy "int" (MemoryTree.charge (getField out "->len" size) n)))

def BankRead.tree (p : BankRead) : Tree :=
  fn "static deque_read" boolean [("m",machineTy), ("id",u), ("age",wide), ("out",outTy)] [ret p.expr]

def BankSelector.tree (p : BankSelector) : Tree :=
  let sel := asTy u (arg "selector" byte)
  let id := var "id" u
  let mode := var "mode" u
  let n := var "count" word
  let ord := asTy word (getField machine "->ordinal" byte)
  let readAt := fun x =>
    ret (call "rs_deque_peek" boolean [ro dTy,u,wide,outTy] [qual dTy deques,id,asTy wide x,out])
  fn "static deque_source" boolean [("m",machineTy), ("selector",byte), ("out",outTy)] [
    decl "id" u (bin ">>" u (bin "-" u sel (ulit p.base)) (lit p.shift)),
    decl "mode" u (bin "&" u sel (ulit p.mask)),
    test (cmp "<=" mode (asTy u (lit p.ageMax))) (readAt mode),
    test (cmp "||" (neg (getField machine "->in_loop" boolean))
      (cmp ">=" id (getField deques "->count" u))) no,
    decl "count" word (getField (bankAt deques id) ".count" word),
    test (cmp ">=" ord n) no,
    readAt (.node "ConditionalOperator:uint32_t" [cmp "==" mode (asTy u (lit p.newest)),ord,
      bin "-" word (bin "-" word n (asTy word (lit 1))) ord])]

end RegScript.RestrictedC
