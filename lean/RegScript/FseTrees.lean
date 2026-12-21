import RegScript.CSourceTree
import RegScript.FsePrograms

/-! Typed C tree interpretation for frequency decoding and distribution.
Distinguish the pre-decrement of the rare slot, post-increments of the
counters, signed frequency promotions and the zero-filled array tail. -/
namespace RegScript.RestrictedC
open CSource (Tree)

private def u := "unsigned int"
private def lit (n : Nat) : Tree := .node s!"IntegerLiteral {n}:int" []
private def unsignedLit (n : Nat) : Tree := .node s!"IntegerLiteral {n}:unsigned int" []
private def cast (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr IntegralCast:{ty}" [x]
private def asType (ty : String) (x : Tree) : Tree := .node s!"CStyleCastExpr IntegralCast:{ty}" [x]
private def uint (n : Nat) := cast u (lit n)
private def storage (name ty : String) : Tree := .node s!"DeclRefExpr VarDecl {name}:{ty}" []
private def read (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr LValueToRValue:{ty}" [x]
private def var (name : String) := read u (storage name u)
private def param (name : String) (ty := u) := read ty (.node s!"DeclRefExpr ParmVarDecl {name}:{ty}" [])
private def decl (name : String) (init : List Tree := []) : Tree :=
  .node "DeclStmt" [.node s!"VarDecl {name}:unsigned int" init]
private def atIndex (ty : String) (ptr index : Tree) : Tree := .node s!"ArraySubscriptExpr:{ty}" [ptr,index]
private def arrayPtr (name ty : String) (n : Nat) : Tree :=
  .node s!"ImplicitCastExpr ArrayToPointerDecay:{ty} *" [storage name s!"{ty}[{n}]"]
private def unary (op ty : String) (x : Tree) : Tree := .node s!"UnaryOperator {op}:{ty}" [x]
private def binary (op ty : String) (x y : Tree) : Tree := .node s!"BinaryOperator {op}:{ty}" [x,y]
private def bin (op : String) := binary op u
private def test (op : String) := binary op "int"
private def update (name op : String) (v : Tree) : Tree :=
  .node s!"CompoundAssignOperator {op}:unsigned int" [storage name u,v]
private def countLoop (name ty : String) (zero limit : Tree) (body : List Tree) : Tree :=
  let i := storage name ty
  .node "ForStmt" [
    .node "DeclStmt" [.node s!"VarDecl {name}:{ty}" [zero]], .node "Empty" [],
    test "<" (read ty i) limit, unary "++" ty i, .node "CompoundStmt" body]

private def call (result name args : String) (xs : List Tree) : Tree :=
  let fn : Tree := .node s!"ImplicitCastExpr FunctionToPointerDecay:{result} (*)({args})" [
    .node s!"DeclRefExpr FunctionDecl {name}:{result} ({args})" []]
  .node ("CallExpr:" ++ result) (fn :: xs)

private def floorLog (x : Tree) := call u "floor_log2" "uint32_t" [x]

private def entry (name ty : String) (i : Tree) : Tree :=
  .node s!"MemberExpr .{name}:{ty}" [atIndex "Z16Entry" (param "table" "Z16Entry *") i]

def FseBuilder.tree (p : FseBuilder) : Tree :=
  let log := param "log"
  let size := read u (storage "size" "const unsigned int")
  let step := read u (storage "step" "const unsigned int")
  let next := arrayPtr "next" "uint16_t" p.capacity
  let s := var "s"
  let symbol := asType "uint8_t" s
  let freq := read "int16_t" (atIndex "const int16_t" (param "freq" "const int16_t *") s)
  let f := cast "int" freq
  let loop := countLoop "s" u (uint 0) (param "count")
  let place := fun index => binary "=" "uint8_t" (entry "symbol" "uint8_t" index) symbol
  let init := loop [
    .node "IfStmt" [test "==" f (unary "-" "int" (lit p.rare)),
      place (unary "--" u (storage "high" u))],
    binary "=" "uint16_t" (atIndex "uint16_t" next s) (cast "uint16_t"
      (.node "ConditionalOperator:int" [test "<" f (lit 0), lit p.rare,
        cast "int" (asType "uint16_t" freq)]))]
  let pos := var "pos"
  let advance := bin "&" (bin "+" pos step) (bin "-" size (uint p.maskBias))
  let spread := loop [countLoop "i" "int" (lit 0) f [
    place pos,
    .node "DoStmt" [.node "CompoundStmt" [bin "=" (storage "pos" u) advance],
      test ">=" pos (var "high")]]]
  let i := var "i"
  let counter := atIndex "uint16_t" next (read "uint8_t" (entry "symbol" "uint8_t" i))
  let bits := var "bits"
  let assemble := countLoop "i" u (uint 0) size [
    decl "state" [cast u (unary "postfix ++" "uint16_t" counter)],
    decl "bits" [bin "-" log (floorLog (var "state"))],
    binary "=" "uint8_t" (entry "bits" "uint8_t" i) (asType "uint8_t" bits),
    binary "=" "uint16_t" (entry "base" "uint16_t" i)
      (asType "uint16_t" (bin "-" (bin "<<" (var "state") bits) size))]
  .node "FunctionDecl static build_fse:void (Z16Entry *, unsigned int, const int16_t *, unsigned int)" [
    .node "ParmVarDecl table:Z16Entry *" [], .node "ParmVarDecl log:unsigned int" [],
    .node "ParmVarDecl freq:const int16_t *" [], .node "ParmVarDecl count:unsigned int" [],
    .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl size:const unsigned int" [bin "<<" (unsignedLit 1) log]],
      .node "DeclStmt" [.node "VarDecl high:unsigned int" [size],
        .node "VarDecl pos:unsigned int" [uint p.initial]],
      .node "DeclStmt" [.node s!"VarDecl next:uint16_t[{p.capacity}]" []],
      init,
      .node "DeclStmt" [.node "VarDecl step:const unsigned int" [
        bin "+" (bin "+" (bin ">>" size (lit p.firstShift)) (bin ">>" size (lit p.secondShift)))
          (uint p.increment)]],
      spread, assemble]]

private def ret (ok : Bool) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [lit ok.toNat]]
private def reject (bad : Tree) : Tree := .node "IfStmt" [bad, ret false]
private def fieldFailed (dest : String) (width : Tree) :=
  unary "!" "int" (call "_Bool" "read_field" "Header *, unsigned int, unsigned int *" [
    unary "&" "Header *" (storage "h" "Header"), width,
    unary "&" "unsigned int *" (storage dest u)])

def FseReader.tree (p : FseReader) (capacity : Nat) : Tree :=
  let input := unary "*" "Input" (param "in" "Input *")
  let log := unary "*" u (param "log" "unsigned int *")
  let size := bin "+" (var "low") (uint p.logBias)
  let freq := arrayPtr "freq" "int16_t" capacity
  let full := reject (test ">=" (var "count") (param "alphabet"))
  let width := var "width"
  let value := var "value"
  let threshold := var "threshold"
  let extra : Tree := .node "IfStmt" [test ">=" value threshold, .node "CompoundStmt" [
    decl "extra", reject (fieldFailed "extra" (uint p.extraBits)),
    .node "IfStmt" [var "extra", update "value" "+=" (bin "-" (bin "<<" (unsignedLit 1) width) threshold)]]]
  let debit : Tree := .node "CompoundStmt" [
    update "remaining" "-=" (.node "ConditionalOperator:unsigned int" [
      value, bin "-" value (uint p.countBias), uint p.rareDebit]),
    unary "++" u (storage "nonzero" u)]
  let skip : Tree := .node "CompoundStmt" [
    decl "skip", .node "DoStmt" [
      .node "CompoundStmt" [reject (fieldFailed "skip" (uint p.skipBits)), update "count" "+=" (var "skip"), full],
      test "==" (var "skip") (uint p.more)]]
  let remaining := var "remaining"
  let counts : Tree := .node "WhileStmt" [remaining, .node "CompoundStmt" [
    full, decl "width" [floorLog (bin "+" remaining (uint p.widthBias))],
    decl "threshold" [bin "-" (bin "-" (bin "<<" (unsignedLit p.scale) width) remaining) (uint p.thresholdBias)],
    decl "value", reject (fieldFailed "value" width), extra,
    binary "=" "int16_t" (atIndex "int16_t" freq (unary "postfix ++" u (storage "count" u)))
      (asType "int16_t" (test "-" (asType "int" value) (lit p.countBias))),
    .node "IfStmt" [test "!=" value (uint p.countBias), debit, skip]]]
  .node "FunctionDecl static read_fse:_Bool (Input *, Z16Entry *, unsigned int *, unsigned int, unsigned int)" [
    .node "ParmVarDecl in:Input *" [], .node "ParmVarDecl table:Z16Entry *" [],
    .node "ParmVarDecl log:unsigned int *" [], .node "ParmVarDecl max_log:unsigned int" [],
    .node "ParmVarDecl alphabet:unsigned int" [],
    .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl h:Header" [
        .node "InitListExpr:Header" [read "Input" input, uint 0, uint 0]]],
      decl "low", reject (test "||" (fieldFailed "low" (uint p.logBits)) (test ">" size (param "max_log"))),
      bin "=" log size, decl "remaining" [bin "<<" (unsignedLit 1) (read u log)],
      .node "DeclStmt" [.node s!"VarDecl freq:int16_t[{capacity}]" [
        .node s!"InitListExpr:int16_t[{capacity}]" [
          .node "ArrayFiller" [.node "ImplicitValueInitExpr:int16_t" [], cast "int16_t" (lit 0)]]]],
      .node "DeclStmt" [.node "VarDecl count:unsigned int" [uint 0],
        .node "VarDecl nonzero:unsigned int" [uint 0]],
      counts, reject (test "<" (var "nonzero") (uint p.minLive)),
      binary "=" "Input" input (read "Input" (.node "MemberExpr .in:Input" [storage "h" "Header"])),
      call "void" "build_fse" "Z16Entry *, unsigned int, const int16_t *, unsigned int"
        [param "table" "Z16Entry *", read u log, .node "ImplicitCastExpr NoOp:const int16_t *" [freq], var "count"],
      ret true]]

end RegScript.RestrictedC
