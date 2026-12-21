import RegScript.EntryPrograms
import RegScript.CSourceTree

/-! The prefix parser and its public callers use size_t at the ABI
boundary and unsigned within the decoder. The checked tree distinguishes
integer promotion from an identity conversion on ILP32. -/
namespace RegScript.RestrictedC

open CSource (Tree)

private def uint := "unsigned int"
private def ptr := "const uint8_t *"

private def load (ty : String) (x : Tree) : Tree :=
  .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [x]

private def cast (ty : String) (x : Tree) : Tree :=
  .node ("ImplicitCastExpr IntegralCast:" ++ ty) [x]

private def widen (narrow : Bool) (x : Tree) : Tree :=
  if narrow then x else cast "size_t" x

private def function (name ret args : String) (params : List Tree)
    (sep := " ") : Tree :=
  .node ("CallExpr:" ++ ret) (
    .node s!"ImplicitCastExpr FunctionToPointerDecay:{ret}{sep}(*)({args})" [
      .node s!"DeclRefExpr FunctionDecl {name}:{ret}{sep}({args})" []] :: params)

private def parameter (name ty : String) : Tree := .node s!"ParmVarDecl {name}:{ty}" []
private def arg (name ty : String) : Tree := load ty (.node s!"DeclRefExpr ParmVarDecl {name}:{ty}" [])
private def ref (name ty : String) : Tree := .node s!"DeclRefExpr VarDecl {name}:{ty}" []
private def variableValue (name ty : String) := load ty (ref name ty)

private def decl (name ty : String) (init : Tree) : Tree :=
  .node "DeclStmt" [.node s!"VarDecl {name}:{ty}" [init]]

private def literal (x : Nat) (ty := "int") : Tree := .node s!"IntegerLiteral {x}:{ty}" []
private def num (x : Nat) := cast uint (literal x)
private def enumRef (name : String) : Tree := .node s!"DeclRefExpr EnumConstantDecl {name}:int" []
private def capacity : Tree := .node "BinaryOperator *:int" [enumRef "SLOTS", enumRef "PAGE"]
private def page := cast uint (enumRef "PAGE")

private def unaryNot (x : Tree) : Tree := .node "UnaryOperator !:int" [x]
private def test (op : String) (l r : Tree) : Tree := .node s!"BinaryOperator {op}:int" [l, r]
private def natural (op : String) (l r : Tree) : Tree := .node s!"BinaryOperator {op}:unsigned int" [l, r]
private def pages (size : Tree) := natural "/" (natural "-" (natural "+" size page) (num 1)) page
private def reject (condition : Tree) : Tree :=
  .node "IfStmt" [condition, .node "ReturnStmt" [num 0]]

private def input := arg "in" "Input *"
private def length := load "size_t" (.node "MemberExpr ->n:size_t" [input])
private def tapeRef : Tree := .node "UnaryOperator *:const uint8_t *" [arg "tape" "const uint8_t **"]
private def tape := load ptr tapeRef
private def size := variableValue "size" uint
private def tagPtr := variableValue "tag" ptr
private def tag := load "uint8_t" (.node "UnaryOperator *:const uint8_t" [tagPtr])

private def take (n : Tree) := function "take" ptr "Input *, size_t" [input, n] ""

private def PrefixLoad.tree (p : PrefixLoad) : Tree :=
  let name := match p with | .le16 => "le16" | .le32 => "le32"
  function name "uint32_t" ptr [variableValue "p" ptr]

private def extended (p : PrefixProgram) : Tree :=
  let short := test "==" (cast "int" tag) (literal p.marker)
  let count := cast "size_t" (.node "ConditionalOperator:int" [
    short, literal p.short.load.bytes, literal p.long.load.bytes])
  let floor : Tree := .node "ConditionalOperator:unsigned int" [
    short, literal p.short.minimum uint, literal p.long.minimum uint]
  .node "IfStmt" [test ">=" (cast "int" tag) (literal p.marker), .node "CompoundStmt" [
    decl "p" ptr (take count),
    reject (unaryNot (variableValue "p" ptr)),
    natural "=" (ref "size" uint) (.node "ConditionalOperator:uint32_t" [
      short, p.short.load.tree, p.long.load.tree]),
    reject (test "||" (test "<" size floor) (test ">" size (cast uint (enumRef "MAX_BYTES"))))]]

private def schedule (p : PrefixProgram) (narrow : Bool) : Tree :=
  let bits := variableValue "bits" uint
  let count := natural "/" (natural "+" bits (num (p.byteBits - 1))) (num p.byteBits)
  let rem := natural "%" bits (num p.byteBits)
  let last := load "uint8_t" (.node "ArraySubscriptExpr:const uint8_t" [
    tape, natural "/" bits (num p.byteBits)])
  .node "IfStmt" [test ">" size (cast uint capacity), .node "CompoundStmt" [
    decl "bits" uint (natural "*" (num p.fieldBits) (natural "-" (pages size) (cast uint (enumRef "SLOTS")))),
    .node "BinaryOperator =:const uint8_t *" [tapeRef, take (widen narrow count)],
    reject (test "||" (unaryNot tape) (test "&&" rem (test ">>" (cast "int" last) rem)))]]

def PrefixProgram.tree (p : PrefixProgram) (narrow : Bool) : Tree :=
  let data := load ptr (.node "MemberExpr ->p:const uint8_t *" [input])
  .node "FunctionDecl static read_prefix:unsigned int (Input *, const uint8_t **)" [
    parameter "in" "Input *", parameter "tape" "const uint8_t **",
    .node "CompoundStmt" [
      reject (test "||" (unaryNot data) (test ">=" length (cast "size_t" (enumRef "MAX_BYTES")))),
      decl "tag" ptr (take (cast "size_t" (literal 1))),
      reject (test "||" (test "||" (unaryNot tagPtr) (unaryNot tag))
        (test "==" (cast "int" tag) (literal p.forbidden))),
      decl "size" uint (cast uint tag),
      extended p,
      .node "BinaryOperator =:const uint8_t *" [tapeRef, .node "ImplicitCastExpr NullToPointer:const uint8_t *" [
        .node "CStyleCastExpr NullToPointer:void *" [literal 0]]],
      schedule p narrow,
      reject (test "||" (unaryNot length) (test "&&" (unaryNot tape) (test ">" length (widen narrow size)))),
      .node "ReturnStmt" [size]]]

private def boolean (b : Bool) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [literal b.toNat]]

private def inputInit : Tree := .node "InitListExpr:Input" [arg "body" ptr, arg "body_size" "size_t"]

private def SizeCheck.treeTest : SizeCheck → Tree
  | .parsed => unaryNot size
  | .destination => unaryNot (arg "decoded_size" "size_t *")
  | .both a b => test "||" a.treeTest b.treeTest

def SizeCheck.tree (p : SizeCheck) (narrow : Bool) : Tree :=
  .node "FunctionDecl z16_size:_Bool (const uint8_t *, size_t, size_t *)" [
    parameter "body" ptr, parameter "body_size" "size_t", parameter "decoded_size" "size_t *",
    .node "CompoundStmt" [
      decl "in" "Input" inputInit,
      .node "DeclStmt" [.node "VarDecl tape:const uint8_t *" []],
      decl "size" uint (function "read_prefix" uint "Input *, const uint8_t **" [
        .node "UnaryOperator &:Input *" [ref "in" "Input"],
        .node "UnaryOperator &:const uint8_t **" [ref "tape" ptr]]),
      .node "IfStmt" [p.treeTest, boolean false],
      .node "BinaryOperator =:size_t" [
        .node "UnaryOperator *:size_t" [arg "decoded_size" "size_t *"], widen narrow size],
      boolean true]]

private def decoded := arg "decoded_size" "size_t"
private def lastUse := arg "last_use" "uint16_t *"

private def DecodeCheck.tree : DecodeCheck → Tree
  | .whole => test ">" decoded (cast "size_t" capacity)
  | .extended => test "<=" decoded (cast "size_t" capacity)
  | .fits => test ">" decoded (cast "size_t" (enumRef "MAX_BYTES"))
  | .table => unaryNot lastUse
  | .both a b => test "||" a.tree b.tree

private def initTable : Tree :=
  let bound := pages (load uint (.node "MemberExpr .size:unsigned int" [ref "out" "Output"]))
  let i := variableValue "i" uint
  .node "ForStmt" [
    decl "i" uint (num 0), .node "Empty" [], test "<" i bound,
    .node "UnaryOperator ++:unsigned int" [ref "i" uint],
    .node "BinaryOperator =:uint16_t" [.node "ArraySubscriptExpr:uint16_t" [lastUse, i],
      .node "CStyleCastExpr IntegralCast:uint16_t" [i]]]

private def zero (ty : String) : Tree := .node ("ImplicitValueInitExpr:" ++ ty) []

def EntryProgram.tree (p : EntryProgram) (narrow : Bool) : Tree :=
  let (name, tail, base, extra, visit, context, table, init) := match p.output with
    | .resident =>
      ("z16_decode", "", "output", [], zero "Z16Page", zero "void *", zero "uint16_t *", [])
    | .visit =>
      ("z16_decode_p2", ", Z16Page, void *", "slots",
       [parameter "visit" "Z16Page", parameter "arg" "void *"],
       arg "visit" "Z16Page", arg "arg" "void *", zero "uint16_t *", [])
    | .plan =>
      ("z16_plan", ", uint16_t *", "slots", [parameter "last_use" "uint16_t *"],
       zero "Z16Page", zero "void *", lastUse, [initTable])
  let conversion := if narrow then "NoOp" else "IntegralCast"
  let out := decl "out" "Output" (.node "InitListExpr:Output" [
    arg base "uint8_t *", zero uint, .node s!"CStyleCastExpr {conversion}:unsigned int" [decoded],
    zero ptr, zero "uint16_t[64]", zero "uint8_t *", visit, context, table])
  let call := function "decode" "_Bool" "Z16Workspace *, Input, Output *" [
    arg "work" "Z16Workspace *", load "Input" (.node "CompoundLiteralExpr:Input" [inputInit]),
    .node "UnaryOperator &:Output *" [ref "out" "Output"]]
  let args := "Z16Workspace *, const uint8_t *, size_t, uint8_t *, size_t" ++ tail
  .node s!"FunctionDecl {name}:_Bool ({args})" ([
    parameter "work" "Z16Workspace *", parameter "body" ptr, parameter "body_size" "size_t",
    parameter base "uint8_t *", parameter "decoded_size" "size_t"] ++ extra ++ [
      .node "CompoundStmt" ([.node "IfStmt" [p.check.tree, boolean false], out] ++
        init ++ [.node "ReturnStmt" [call]])])

end RegScript.RestrictedC
