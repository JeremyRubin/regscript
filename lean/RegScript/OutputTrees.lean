import RegScript.EntropyTrees
import RegScript.OutputPrograms

/-! Typed output trees, including the order of owner replacement,
source checking, last-use recording, copying and notification. -/
namespace RegScript.RestrictedC
open CSource (Tree)
open DecoderTree

private def out := param "out" "Output *"
private def outArg : Tree := .node "ParmVarDecl out:Output *" []
private def lengthArg : Tree := .node "ParmVarDecl length:unsigned int" []
private def field (name ty : String) := member ("->" ++ name) ty out
private def position := read u (field "pos" u)
private def page := cast u (.node "DeclRefExpr EnumConstantDecl PAGE:int" [])
private def base := read "uint8_t *" (field "base" "uint8_t *")
private def current := field "current" "uint8_t *"
private def pageBase := binary "+" "uint8_t *" base (bin "*" (var "slot") page)
private def slot (index : Tree) := call u "page_slot" "const Output *, unsigned int"
  [.node "ImplicitCastExpr NoOp:const Output *" [out], index]
private def ownerSlot := atIndex "uint16_t"
  (decay "uint16_t" (field "owner" "uint16_t[64]")) (var "slot")
private def asConst (x : Tree) : Tree := .node "ImplicitCastExpr NoOp:const uint8_t *" [x]

def DestinationProgram.tree (p : DestinationProgram) : Tree :=
  let offset := bin "%" position page
  .node "FunctionDecl static destination:uint8_t *(Output *)" [outArg, block [
    .node "IfStmt" [test "==" offset (uint p.boundary), block [
      decl "page" u [bin "/" position page], decl "slot" u [slot (var "page")],
      binary "=" "uint16_t" ownerSlot (asType "uint16_t" (var "page")),
      binary "=" "uint8_t *" current pageBase]],
    .node "ReturnStmt" [binary "+" "uint8_t *" (read "uint8_t *" current) offset]]]

def AdvanceProgram.tree (p : AdvanceProgram) (narrow : Bool) : Tree :=
  let start := var "start"
  let mask := unary "~" u (bin "-" page (unsignedLit p.maskBias))
  let visit := read "Z16Page" (field "visit" "Z16Page")
  let full := test "==" (bin "%" position page) (uint p.boundary)
  let done := test "==" position (read u (field "size" u))
  .node "FunctionDecl static advance:void (Output *, unsigned int)" [
    outArg, .node "ParmVarDecl n:unsigned int" [], block [
      decl "start" u [bin "&" position mask], update "+=" u (field "pos" u) (param "n"),
      .node "IfStmt" [test "&&" visit (test "||" full done), block [
        .node "CallExpr:void" [visit, read "void *" (field "arg" "void *"), widen narrow start,
          asConst (read "uint8_t *" current), widen narrow (bin "-" position start)]]]]]

private def point : FragmentEnd → Tree
  | .destination => position
  | .source => var "source"

private def sizeAt (side : FragmentEnd) (length : Tree) :=
  let room := bin "-" page (bin "%" (point side) page)
  call u "smaller" "unsigned int, unsigned int" [length, room]

private def getDestination := call "uint8_t *" "destination" "Output *" [out] ""
private def advance := call "void" "advance" "Output *, unsigned int" [out, var "n"]
private def consume := update "-=" u (arg "length") (var "n")

def FragmentEnd.literalTree (side : FragmentEnd) : Tree :=
  let length := param "length"
  let copy := fun dst n => call "_Bool" "copy_literals" "const Frame *, Literals *, uint8_t *, unsigned int"
    [param "f" "const Frame *", param "lit" "Literals *", dst, n]
  let direct := block [
    decl "dst" "uint8_t *" [binary "+" "uint8_t *" base position],
    update "+=" u (field "pos" u) length,
    .node "ReturnStmt" [copy (var "dst" "uint8_t *") length]]
  let paged := block [
    decl "n" u [sizeAt side length], reject (neg (copy getDestination (var "n"))), advance, consume]
  .node "FunctionDecl static emit_literals:_Bool (const Frame *, Output *, Literals *, unsigned int)" [
    .node "ParmVarDecl f:const Frame *" [], outArg, .node "ParmVarDecl lit:Literals *" [], lengthArg,
    block [.node "IfStmt" [neg length, ret true], .node "IfStmt" [neg (read ptr (field "tape" ptr)), direct],
      .node "WhileStmt" [length, paged], ret true]]

def PagedMatchProgram.tree (p : PagedMatchProgram) : Tree :=
  let length := param "length"
  let d := param "distance"
  let window := cast u (.node "DeclRefExpr EnumConstantDecl P2_WINDOW:int" [])
  let pageOf := fun side => bin "/" (point side) page
  let last := read "uint16_t *" (field "last_use" "uint16_t *")
  let record : Tree := .node "IfStmt" [last, binary "=" "uint16_t"
    (atIndex "uint16_t" last (pageOf p.recordFrom)) (asType "uint16_t" (pageOf p.recordTo))]
  let source := binary "+" "uint8_t *" pageBase (bin "%" (var "source") page)
  let copy := call "void" "copy_match" "uint8_t *, const uint8_t *, unsigned int, unsigned int"
    [var "dst" "uint8_t *", asConst source, d, var "n"]
  let body := block [
    decl "dst" "uint8_t *" [getDestination], decl "source" u [bin "-" position d],
    decl "slot" u [slot (pageOf p.owner)],
    reject (test "!=" (cast u (read "uint16_t" ownerSlot)) (pageOf p.owner)), record,
    decl "n" u [sizeAt p.first length], bin "=" (storage "n") (sizeAt p.second (var "n")),
    copy, advance, consume]
  .node "FunctionDecl static emit_paged_match:_Bool (Output *, unsigned int, unsigned int)" [
    outArg, .node "ParmVarDecl distance:unsigned int" [], lengthArg, block [
      reject (test "||" (test "||" (neg d) (test ">" d position)) (test ">" d window)),
      .node "WhileStmt" [length, body], ret true]]

end RegScript.RestrictedC
