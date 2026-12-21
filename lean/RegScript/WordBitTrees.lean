import RegScript.CSourceTree
import RegScript.WordBits

/-! Expression trees for the compact decoder's bit and offset operations.
Keep the conversions inserted by the C implementation in the comparison. -/
namespace RegScript.RestrictedC
open CSource (Tree)

private def lit (n : Nat) : Tree := .node s!"IntegerLiteral {n}:int" []
private def cast (ty : String) (a : Tree) : Tree := .node s!"ImplicitCastExpr IntegralCast:{ty}" [a]
private def explicitCast (ty : String) (a : Tree) : Tree := .node s!"CStyleCastExpr IntegralCast:{ty}" [a]
private def uint (n : Nat) := cast "unsigned int" (lit n)
private def read (ty : String) (a : Tree) : Tree := .node s!"ImplicitCastExpr LValueToRValue:{ty}" [a]
private def arg (name ty : String) := read ty (.node s!"DeclRefExpr ParmVarDecl {name}:{ty}" [])
private def localVar (name ty : String) : Tree := .node s!"DeclRefExpr VarDecl {name}:{ty}" []
private def bin (op ty : String) (a b : Tree) : Tree := .node s!"BinaryOperator {op}:{ty}" [a,b]
private def unsigned (op : String) := bin op "unsigned int"
private def byte (base i : Tree) := read "uint8_t" (.node "ArraySubscriptExpr:const uint8_t" [base,i])
private def ret (a : Tree) : Tree := .node "ReturnStmt" [a]
private def retBool (ok : Bool) := ret (.node "ImplicitCastExpr IntegralToBoolean:_Bool" [lit ok.toNat])

def BitStart.tree (p : BitStart) : Tree :=
  let input : Tree := .node "DeclRefExpr ParmVarDecl in:Input" []
  let size := read "size_t" (.node "MemberExpr .n:size_t" [input])
  let ptr := read "const uint8_t *" (.node "MemberExpr .p:const uint8_t *" [input])
  let pos := bin "-" "size_t" size (cast "size_t" (lit p.tailBytes))
  let last := byte ptr pos
  let out := arg "b" "Bits *"
  let log : Tree := .node "CallExpr:unsigned int" [
    .node "ImplicitCastExpr FunctionToPointerDecay:unsigned int (*)(uint32_t)" [
      .node "DeclRefExpr FunctionDecl floor_log2:unsigned int (uint32_t)" []], cast "uint32_t" last]
  .node "FunctionDecl static start_bits:_Bool (Bits *, Input)" [
    .node "ParmVarDecl b:Bits *" [], .node "ParmVarDecl in:Input" [],
    .node "CompoundStmt" [
      .node "IfStmt" [bin "||" "int" (.node "UnaryOperator !:int" [size])
        (.node "UnaryOperator !:int" [last]), retBool false],
      bin "=" "const uint8_t *" (.node "MemberExpr ->base:const uint8_t *" [out]) ptr,
      unsigned "=" (.node "MemberExpr ->left:unsigned int" [out])
        (unsigned "+" (unsigned "*" (explicitCast "unsigned int" pos) (uint p.byteBits)) log),
      retBool true]]

private def call32 (ptr : Tree) : Tree := .node "CallExpr:uint32_t" [
  .node "ImplicitCastExpr FunctionToPointerDecay:uint32_t (*)(const uint8_t *)" [
    .node "DeclRefExpr FunctionDecl le32:uint32_t (const uint8_t *)" []], ptr]

def LookProgram.tree (p : LookProgram) : Tree :=
  let input := arg "b" "const Bits *"
  let left := read "unsigned int" (.node "MemberExpr ->left:const unsigned int" [input])
  let base := read "const uint8_t *" (.node "MemberExpr ->base:const uint8_t *const" [input])
  let n := read "unsigned int" (localVar "n" "unsigned int")
  let ptr := read "const uint8_t *" (localVar "p" "const uint8_t *")
  let word := localVar "word" "uint64_t"
  let i := localVar "i" "unsigned int"
  let wide : Tree := .node "CompoundStmt" [
    .node "DeclStmt" [.node "VarDecl p:const uint8_t *" [
      bin "-" "const uint8_t *" (bin "+" "const uint8_t *" base n) (lit p.bytes)]],
    bin "=" "uint64_t" word (bin "|" "uint64_t" (cast "uint64_t" (call32 ptr))
      (bin "<<" "uint64_t"
        (explicitCast "uint64_t" (call32 (bin "+" "const uint8_t *" ptr (lit p.half))))
        (lit p.halfBits)))]
  let narrow : Tree := .node "CompoundStmt" [
    bin "=" "uint64_t" word (cast "uint64_t" (lit 0)),
    .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:unsigned int" [uint 0]], .node "Empty" [],
      bin "<" "int" (read "unsigned int" i) n, .node "UnaryOperator ++:unsigned int" [i],
      bin "=" "uint64_t" word (bin "|" "uint64_t"
        (bin ">>" "uint64_t" (read "uint64_t" word) (lit p.byteBits))
        (bin "<<" "uint64_t" (explicitCast "uint64_t" (byte base (read "unsigned int" i)))
          (lit p.lastBits)))]]
  .node "FunctionDecl static inline look:uint64_t (const Bits *)" [
    .node "ParmVarDecl b:const Bits *" [],
    .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl n:unsigned int" [
        unsigned "/" (unsigned "+" left (uint p.mask)) (uint p.byteBits)]],
      .node "DeclStmt" [.node "VarDecl word:uint64_t" []],
      .node "IfStmt" [bin ">=" "int" n (uint p.bytes), wide, narrow],
      ret (bin "<<" "uint64_t" (read "uint64_t" word)
        (unsigned "&" (unsigned "-" (.node "IntegerLiteral 0:unsigned int" []) left) (uint p.mask)))],
    .node "AlwaysInlineAttr" []]

def FieldProgram.tree (p : FieldProgram) : Tree :=
  let word : Tree := .node "UnaryOperator *:uint64_t" [arg "word" "uint64_t *"]
  let width := arg "width" "unsigned int"
  let first := bin ">>" "uint64_t" (read "uint64_t" word) (lit p.splitAt)
  .node "FunctionDecl static field:unsigned int (uint64_t *, unsigned int)" [
    .node "ParmVarDecl word:uint64_t *" [], .node "ParmVarDecl width:unsigned int" [],
    .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl value:unsigned int" [
        explicitCast "unsigned int" (bin ">>" "uint64_t" first (unsigned "-" (uint p.rest) width))]],
      .node "CompoundAssignOperator <<=:uint64_t" [word,width],
      ret (read "unsigned int" (localVar "value" "unsigned int"))]]

private def recent (i : Tree) : Tree :=
  .node "ArraySubscriptExpr:unsigned int" [arg "recent" "unsigned int *", i]

def OffsetProgram.tree (p : OffsetProgram) : Tree :=
  let value := arg "value" "unsigned int"
  let noLit := cast "unsigned int" (arg "no_literals" "_Bool")
  let i := localVar "index" "unsigned int"
  let d := localVar "offset" "unsigned int"
  let index := read "unsigned int" i
  let offset := read "unsigned int" d
  let first := read "unsigned int" (recent (lit 0))
  let old : Tree := .node "CompoundStmt" [
    unsigned "=" i (unsigned "+" (unsigned "-" value (uint p.firstCode)) noLit),
    .node "IfStmt" [.node "UnaryOperator !:int" [index], ret first],
    unsigned "=" d (.node "ConditionalOperator:unsigned int" [
      bin "==" "int" index (uint p.repeats), unsigned "-" first (uint p.decrement),
      read "unsigned int" (recent index)])]
  let fresh : Tree := .node "CompoundStmt" [
    unsigned "=" d (unsigned "-" value (uint p.repeats))]
  .node "FunctionDecl static inline resolve_offset:unsigned int (unsigned int, _Bool, unsigned int *)" [
    .node "ParmVarDecl value:unsigned int" [], .node "ParmVarDecl no_literals:_Bool" [],
    .node "ParmVarDecl recent:unsigned int *" [],
    .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl index:unsigned int" [uint p.repeats],
        .node "VarDecl offset:unsigned int" []],
      .node "IfStmt" [bin "<=" "int" value (uint p.repeats), old, fresh],
      .node "IfStmt" [bin ">" "int" index (uint p.moveAbove),
        unsigned "=" (recent (lit 2)) (read "unsigned int" (recent (lit 1)))],
      unsigned "=" (recent (lit 1)) first,
      unsigned "=" (recent (lit 0)) offset,
      ret offset],
    .node "AlwaysInlineAttr" []]

end RegScript.RestrictedC
