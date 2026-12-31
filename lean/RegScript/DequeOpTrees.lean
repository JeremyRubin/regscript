import RegScript.DequeOps
import RegScript.DequeTrees

namespace RegScript.RestrictedC
open CSource (Tree)
open MemoryTree

private def localDecl (name ty : String) : Tree := .node "DeclStmt" [.node s!"VarDecl {name}:{ty}" []]
private def addr (name ty : String) := un "&" (ty ++ " *") (refVar name ty)
private def block (body : List Tree) : Tree := .node "CompoundStmt" body
private def reader := arg "r" "Reader *"
private def uintLit (n : Nat) := asTy u (lit n)
private def byteRead (name : String) := call "rs_byte" boolean ["Reader *","uint8_t *"] [reader,addr name byte]
private def localSpan := refVar "word" span
private def input := arg "operand" byte
private def operand := asTy "int" input
private def age := un "*" wide (arg "age" "uint64_t *")
private def ordinalRef := asTy u (getField machine "->ordinal" byte)
private def putAge (v : Tree) := bin "=" wide age (asTy wide v)
private def elseIf (cond : Tree) (body : List Tree) (next : Tree) : Tree :=
  .node "IfStmt" [cond,block body,next]

private def wordLoop (width : Nat) : Tree :=
  let i := var "i" u
  let data := getField localSpan ".data" cptr
  .node "ForStmt" [decl "i" u (uintLit 0), .node "Empty" [], cmp "<" i (uintLit width),
    un "++" u (refVar "i" u), bin "=" wide age (bin "|" wide
      (bin "<<" wide (load wide age) (lit 8))
      (asTy wide (load byte (subscript (ro byte) data (bin "-" u (uintLit (width - 1)) i)))))]

def BankOpProgram.ageTree (p : BankOpProgram) : Tree :=
  let sub := fun n => bin "-" u (asTy u input) (ulit n)
  let read := call "read_cell" boolean [machineTy,u,outTy]
    [machine, asTy u (bin "-" "int" operand (lit p.reg)), addr "word" span]
  let maxReg := bin "+" "int" (lit p.reg) (.node "DeclRefExpr EnumConstantDecl RS_REGISTERS:int" [])
  let extended := call "rs_uleb32" boolean ["Reader *","uint32_t *"] [reader,addr "extended" word]
  let number := fun name => asTy "int" (call "rs_uleb32" boolean ["Reader *","uint32_t *"] [reader,addr name word])
  let cursor := call "rs_cursor" boolean [dTy,word,word,"unsigned int *","uint64_t *"]
    [getField machine "->deques" dTy, var "selector" word, var "n" word, addr "bound" u, arg "age" "uint64_t *"]
  let branch :=
    elseIf (cmp "<" operand (lit p.ordinal)) [putAge input] <|
    elseIf (cmp "&&" (cmp ">=" operand (lit p.doubleEnd)) (cmp "<=" operand (lit (p.doubleEnd+7)))) [
      localDecl "upper" byte, test (neg (byteRead "upper")) no,
      putAge (bin "+" u (bin "+" u (ulit p.ordinal) (sub p.doubleEnd))
        (bin "*" u (ulit 8) (asTy u (var "upper" byte))))] <|
    elseIf (cmp "==" operand (lit 248)) [
      .node "DeclStmt" [.node "VarDecl selector:uint32_t" [], .node "VarDecl n:uint32_t" []],
      localDecl "bound" u,
      ret (truth (cmp "&&" (cmp "&&" (cmp "&&" (number "selector") (number "n")) (asTy "int" cursor))
        (cmp "==" (var "bound" u) (arg "bank" u))))] <|
    elseIf (cmp "==" operand (lit p.escaped)) [
      localDecl "extended" word, test (neg extended) no, putAge (var "extended" word)] <|
    elseIf (cmp "&&" (cmp ">=" operand (lit p.reg)) (cmp "<" operand maxReg)) [
      localDecl "word" span,
      test (cmp "||" (neg read) (cmp "!=" (getField localSpan ".len" size) (asTy size (lit p.width)))) no,
      putAge (lit 0), wordLoop p.width] <|
    elseIf (neg (getField machine "->in_loop" boolean)) [no] <|
    elseIf (cmp "<" operand (lit p.reverse)) [putAge (bin "+" u (sub p.ordinal) ordinalRef)] <|
    elseIf (cmp "<" operand (lit p.reg)) [
      test (cmp "<" (sub p.reverse) ordinalRef) no, putAge (bin "-" u (sub p.reverse) ordinalRef)] <|
    elseIf (cmp "&&" (cmp ">=" operand (lit p.double)) (cmp "<" operand (lit p.doubleEnd))) [
      putAge (bin "+" u (sub p.double) (bin "*" u (ulit 2) ordinalRef))] (block [no])
  fn "static deque_age" boolean [("m",machineTy), ("r","Reader *"), ("bank",u), ("operand",byte), ("age","uint64_t *")]
    [branch, yes]

private def kind := arg "kind" u
private def op := var "op" u
private def bank := var "bank" u
private def d := var "d" dTy
private def reg := arg "reg" u
private def value := var "value" span
private def target := var "target" bTy
private def valueAddr := addr "value" span
private def tagRef (t : BankTag) : Tree := .node s!"DeclRefExpr EnumConstantDecl {t.name}:int" []
private def opIs (t : BankTag) := cmp "==" op (asTy u (tagRef t))
private def label (t : BankTag) (body : Tree) : Tree :=
  .node "CaseStmt" [asTy u (.node "ConstantExpr:int" [tagRef t]),body]
private def step (lhs call : Tree) := cmp "&&" lhs (asTy "int" call)
private def pair (a b : Tree) := step (asTy "int" a) b
private def readCell := call "read_cell" boolean [machineTy,u,outTy] [machine,reg,valueAddr]
private def writeValue (v : Tree) := call "rs_write_value" boolean [machineTy,u,span] [machine,reg,v]
private def cost (p : BankOpProgram) := charge (getField (refVar "value" span) ".len" size) p.unit

private def indexed (p : BankOpProgram) :=
  let ageVar := var "age" wide
  let count := getField target "->count" word
  let position := bin "-" word (bin "-" word count (asTy word (lit 1))) (cCast word ageVar)
  let decode := call "deque_age" boolean [machineTy,"Reader *",u,byte,"uint64_t *"]
    [machine,reader,bank,var "operand" byte,addr "age" wide]
  let fetch := call "deque_read" boolean [machineTy,u,wide,outTy] [machine,bank,ageVar,valueAddr]
  let store := call "deque_store" boolean [dTy,bTy,word,span] [d,target,position,value]
  let live := cmp "<" ageVar (asTy wide count)
  label .read <| label .bwrite <| block [
    localDecl "operand" byte, localDecl "age" wide,
    test (cmp "||" (neg (byteRead "operand")) (neg decode)) no,
    test (opIs .read) (ret (truth (pair fetch (writeValue value)))),
    decl "target" bTy (un "&" bTy (bankAt d bank)),
    ret (truth (step (step (step live readCell) (cost p)) store))]

private def pushFront (p : BankOpProgram) :=
  let first := field target "->first" word
  let count := field target "->count" word
  let capacity := getField target "->capacity" word
  let dec := fun x => bin "-" word x (asTy word (lit 1))
  let store := call "deque_store" boolean [dTy,bTy,word,span] [d,target,asTy word (lit 0),value]
  label .pushFront <| block [
    decl "target" bTy (un "&" bTy (bankAt d bank)),
    test (cmp "||" (cmp "||" (cmp "==" (load word count) capacity) (neg readCell)) (neg (cost p))) no,
    bin "=" word first (.node "ConditionalOperator:uint32_t"
      [load word first, dec (load word first), dec capacity]),
    test (neg store) no, un "++" word count, yes]

private def pushes (p : BankOpProgram) :=
  let push := call "deque_push" boolean [dTy,u,span,boolean] [d,bank,value,truth (opIs .write)]
  label .write <| label .push <| ret (truth (step (pair readCell (cost p)) push))

private def pops (p : BankOpProgram) :=
  let pop := call "deque_pop" boolean [dTy,u,boolean,outTy] [d,bank,truth (opIs .popFront),valueAddr]
  label .pop <| label .popFront <| ret (truth (step (pair pop (cost p)) (writeValue value)))

private def countByte : Option Nat → Tree
  | none => asTy byte (lit 0)
  | some 0 => cCast byte (var "n" word)
  | some shift => cCast byte (bin ">>" word (var "n" word) (lit shift))

private def countCase (p : BankOpProgram) (size32 : Bool) :=
  let ty := s!"uint8_t[{p.countBytes.length}]"
  let localWord := refVar "word" ty
  let data := qual ptr (.node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *" [localWord])
  let len := Tree.node ("UnaryExprOrTypeTraitExpr sizeof:" ++ (if size32 then u else "unsigned long")) [localWord]
  let result := load span (.node "CompoundLiteralExpr:RsSpan" [.node "InitListExpr:RsSpan" [data,len]])
  label .count <| block [
    decl "n" word (getField (bankAt d bank) ".count" word),
    decl "word" ty (.node ("InitListExpr:" ++ ty) (p.countBytes.map countByte)),
    ret (writeValue result)]

def BankOpProgram.opTree (p : BankOpProgram) (size32 : Bool) : Tree :=
  let set := fun name value => bin "=" u (refVar name u) value
  let tags := p.tags.map fun t => Tree.node s!"EnumConstantDecl {t.name}:int" []
  fn "rs_deque_op" boolean [("m",machineTy), ("r","Reader *"), ("kind",u), ("reg",u)] [
    .node "DeclStmt" [.node "EnumDecl" tags],
    .node "DeclStmt" [.node "VarDecl op:unsigned int" [], .node "VarDecl bank:unsigned int" []],
    elseIf (cmp "<" kind (uintLit p.extended)) [
      set "op" (bin ">>" u (bin "-" u kind (uintLit p.ordinal)) (lit p.shift)),
      set "bank" (bin "&" u kind (uintLit p.mask))] (block [
        localDecl "id" byte, test (neg (byteRead "id")) no,
        set "op" (bin "-" u kind (uintLit p.extended)),
        test (cmp "&&" (opIs .push) (bin "&" "int" (asTy "int" (var "id" byte)) (lit 64))) (block [
          set "op" (asTy u (tagRef .pushFront)),
          .node "CompoundAssignOperator &= [int,int]:uint8_t" [refVar "id" byte,lit 191]]),
        set "bank" (asTy u (var "id" byte))]),
    decl "d" dTy deques,
    test (cmp ">=" bank (getField d "->count" u)) no,
    localDecl "value" span,
    .node "SwitchStmt" [op,block [indexed p,pushFront p,pushes p,pops p,countCase p size32,.node "DefaultStmt" [no]]]]

end RegScript.RestrictedC
