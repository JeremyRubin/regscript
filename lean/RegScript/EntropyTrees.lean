import RegScript.CSourceTree
import RegScript.EntropyPrograms

/-! Expected declaration trees for the weight streams and Huffman table.
Keep the integer promotions, the final two symbols and the distinction
between filling each rank and advancing its starting address. -/
namespace RegScript.RestrictedC
open CSource (Tree)

namespace DecoderTree

def u := "unsigned int"
def ptr := "const uint8_t *"
def lit (n : Nat) : Tree := .node s!"IntegerLiteral {n}:int" []
def unsignedLit (n : Nat) : Tree := .node s!"IntegerLiteral {n}:unsigned int" []
def cast (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr IntegralCast:{ty}" [x]
def asType (ty : String) (x : Tree) : Tree := .node s!"CStyleCastExpr IntegralCast:{ty}" [x]
def uint (n : Nat) := cast u (lit n)
def widen (narrow : Bool) (x : Tree) := if narrow then x else cast "size_t" x
def storage (name : String) (ty := u) : Tree := .node s!"DeclRefExpr VarDecl {name}:{ty}" []
def read (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr LValueToRValue:{ty}" [x]
def var (name : String) (ty := u) := read ty (storage name ty)
def arg (name : String) (ty := u) : Tree := .node s!"DeclRefExpr ParmVarDecl {name}:{ty}" []
def param (name : String) (ty := u) := read ty (arg name ty)
def decl (name ty : String) (init : List Tree := []) : Tree :=
  .node "DeclStmt" [.node s!"VarDecl {name}:{ty}" init]
def member (name ty : String) (x : Tree) : Tree := .node s!"MemberExpr {name}:{ty}" [x]
def atIndex (ty : String) (ptr index : Tree) : Tree := .node s!"ArraySubscriptExpr:{ty}" [ptr,index]
def decay (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr ArrayToPointerDecay:{ty} *" [x]
def unary (op ty : String) (x : Tree) : Tree := .node s!"UnaryOperator {op}:{ty}" [x]
def binary (op ty : String) (x y : Tree) : Tree := .node s!"BinaryOperator {op}:{ty}" [x,y]
def bin (op : String) := binary op u
def test (op : String) := binary op "int"
def neg := unary "!" "int"
def update (op ty : String) (x y : Tree) : Tree :=
  .node s!"CompoundAssignOperator {op}:{ty}" [x,y]
def block (body : List Tree) : Tree := .node "CompoundStmt" body
def loop (name : String) (init test step body : Tree) : Tree :=
  .node "ForStmt" [decl name u [init], .node "Empty" [], test, step, body]
def countLoop (limit : Tree) :=
  loop "i" (uint 0) (test "<" (var "i") limit) (unary "++" u (storage "i"))
def call (result name args : String) (xs : List Tree) (sep := " ") : Tree :=
  let fn : Tree := .node s!"ImplicitCastExpr FunctionToPointerDecay:{result}{sep}(*)({args})" [
    .node s!"DeclRefExpr FunctionDecl {name}:{result}{sep}({args})" []]
  .node ("CallExpr:" ++ result) (fn :: xs)
def retBool (x : Tree) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [x]]
def ret (ok : Bool) := retBool (lit ok.toNat)
def reject (bad : Tree) : Tree := .node "IfStmt" [bad, ret false]
def takeBytes (input n : Tree) := call ptr "take" "Input *, size_t" [input, n] ""
def subInput (name : String) (input n : Tree) :=
  decl name "Input" [.node "InitListExpr:Input" [takeBytes input n, n]]
def missing (name : String) := neg (read ptr (member ".p" ptr (storage name "Input")))
def lookBits (b : Tree) :=
  call "uint64_t" "look" "const Bits *" [.node "ImplicitCastExpr NoOp:const Bits *" [b]]
def start (b input : Tree) := call "_Bool" "start_bits" "Bits *, Input" [b,input]

end DecoderTree
open DecoderTree

def WeightProgram.tree (p : WeightProgram) : Tree :=
  let tableTy := s!"Z16Entry[{p.tableSize}]"
  let table := decay "Z16Entry" (storage "table" tableTy)
  let input := arg "in" "Input"
  let fse := call "_Bool" "read_fse" "Input *, Z16Entry *, unsigned int *, unsigned int, unsigned int"
    [unary "&" "Input *" input, table, unary "&" "unsigned int *" (storage "log"), uint p.maxLog, uint p.alphabet]
  let b := unary "&" "Bits *" (storage "b" "Bits")
  let left := member ".left" u (storage "b" "Bits")
  let init := bin "*" (uint p.states) (var "log")
  let word := storage "word" "uint64_t"
  let field := fun width => call u "field" "uint64_t *, unsigned int" [unary "&" "uint64_t *" word, width]
  let entry := storage "entry" "Z16Entry"
  let bits := cast u (read "uint8_t" (member ".bits" "uint8_t" entry))
  let base := cast u (read "uint16_t" (member ".base" "uint16_t" entry))
  let symbol := fun i e => binary "=" "uint8_t" (atIndex "uint8_t" (param "weights" "uint8_t *") i)
    (read "uint8_t" (member ".symbol" "uint8_t" e))
  let i := var "i"
  let second := var "second"
  let emit := countLoop (uint p.rounds) (block [
    decl "entry" "Z16Entry" [read "Z16Entry" (atIndex "Z16Entry" table (var "first"))],
    symbol i entry,
    .node "IfStmt" [test ">" bits (read u left), block [
      symbol (bin "+" i (uint 1)) (atIndex "Z16Entry" table second),
      bin "=" (unary "*" u (param "count" "unsigned int *")) (bin "+" i (uint p.states)), ret true]],
    bin "=" (storage "first") second, binary "=" "uint64_t" word (lookBits b),
    bin "=" (storage "second") (bin "+" base (field bits)), update "-=" u left bits])
  .node "FunctionDecl static read_weights:_Bool (Input, uint8_t *, unsigned int *)" [
    .node "ParmVarDecl in:Input" [], .node "ParmVarDecl weights:uint8_t *" [],
    .node "ParmVarDecl count:unsigned int *" [], block [
      decl "table" tableTy, decl "log" u, decl "b" "Bits",
      reject (test "||" (test "||" (neg fse) (neg (start b (read "Input" input)))) (test "<" (read u left) init)),
      decl "word" "uint64_t" [lookBits b], decl "first" u [field (var "log")],
      decl "second" u [field (var "log")], update "-=" u left init, emit, ret false]]

def HuffmanProgram.tree (p : HuffmanProgram) (narrow : Bool) : Tree :=
  let input := param "in" "Input *"
  let header := read "uint8_t" (unary "*" "const uint8_t" (var "header" ptr))
  let ty := s!"uint8_t[{weightsProgram.capacity}]"
  let weights := decay "uint8_t" (storage "weights" ty)
  let i := var "i"
  let count := var "count"
  let w := var "w"
  let weight := atIndex "uint8_t" weights i
  let byte := cast "int" (read "uint8_t" (atIndex "const uint8_t" (var "p" ptr) (bin "/" i (uint p.perByte))))
  let direct := block [
    bin "=" (storage "count") (cast u (test "-" (cast "int" header) (lit p.bias))),
    decl "p" ptr [takeBytes input (widen narrow (bin "/" (bin "+" count (uint 1)) (uint p.perByte)))],
    reject (neg (var "p" ptr)),
    countLoop count (binary "=" "uint8_t" weight (cast "uint8_t" (.node "ConditionalOperator:int" [
      bin "&" i (uint 1), test "&" byte (lit p.weightMask), test ">>" byte (lit p.weightBits)])))]
  let compressed := block [
    subInput "encoded" input (cast "size_t" header),
    reject (test "||" (missing "encoded") (neg (call "_Bool" "read_weights" "Input, uint8_t *, unsigned int *"
      [var "encoded" "Input", weights, unary "&" "unsigned int *" (storage "count")])))]
  let rankTy := s!"unsigned int[{p.rankCount}]"
  let rank := atIndex u (decay u (storage "ranks" rankTy))
  let first := read u (rank (lit 1))
  let log := unary "*" u (param "log" "unsigned int *")
  let total := var "total"
  let rest := var "rest"
  let shift := bin "-" w (uint 1)
  let mass := bin "<<" (unsignedLit 1) shift
  let width := fun x => bin "+" (call u "floor_log2" "uint32_t" [x]) (uint 1)
  let readWeight := decl "w" u [cast u (read "uint8_t" weight)]
  let tally := countLoop count (block [
    readWeight, reject (test ">" w (uint p.maxWeight)),
    .node "IfStmt" [w, update "+=" u (storage "total") mass], unary "++" u (rank w)])
  let addresses := loop "w" (uint 1) (test "<=" w (read u log)) (unary "++" u (storage "w")) (block [
    decl "n" u [bin "<<" (read u (rank w)) shift],
    bin "=" (rank w) (var "pos"), update "+=" u (storage "pos") (var "n")])
  let write := countLoop count (block [
    readWeight, .node "IfStmt" [neg w, .node "ContinueStmt" []],
    decl "entry" "uint16_t" [asType "uint16_t" (bin "|" (bin "<<" i (lit p.symbolShift))
      (bin "-" (bin "+" (read u log) (uint 1)) w))],
    loop "n" mass (var "n") (unary "--" u (storage "n"))
      (binary "=" "uint16_t" (atIndex "uint16_t" (param "table" "uint16_t *")
        (unary "postfix ++" u (rank w))) (var "entry" "uint16_t"))])
  .node "FunctionDecl static read_huffman:_Bool (Input *, uint16_t *, unsigned int *)" [
    .node "ParmVarDecl in:Input *" [], .node "ParmVarDecl table:uint16_t *" [],
    .node "ParmVarDecl log:unsigned int *" [], block [
      decl "header" ptr [takeBytes input (cast "size_t" (lit 1))], reject (neg (var "header" ptr)),
      decl "count" u, decl "weights" ty,
      .node "IfStmt" [test ">=" (cast "int" header) (lit p.directAt), direct, compressed],
      .node "DeclStmt" [.node "VarDecl total:unsigned int" [uint 0],
        .node s!"VarDecl ranks:{rankTy}" [.node s!"InitListExpr:{rankTy}" [
          .node "ArrayFiller" [.node "ImplicitValueInitExpr:unsigned int" [], uint 0]]]],
      tally, reject (test "||" (neg total) (test ">=" total (uint p.limit))),
      bin "=" log (width total), decl "rest" u [bin "-" (bin "<<" (unsignedLit 1) (read u log)) total],
      reject (bin "&" rest (bin "-" rest (uint 1))), decl "last" u [width rest],
      binary "=" "uint8_t" (atIndex "uint8_t" weights (unary "postfix ++" u (storage "count")))
        (asType "uint8_t" (var "last")), unary "++" u (rank (var "last")),
      reject (test "||" (test "<" first (uint p.minRank)) (bin "&" first (uint 1))),
      decl "pos" u [uint 0], addresses, write, ret true]]

end RegScript.RestrictedC
