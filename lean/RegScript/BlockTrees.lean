import RegScript.BlockPrograms
import RegScript.CSourceTree

/-! Structural lowering of the block programs. Integer promotions,
zero-filled frame fields, short-circuit evaluation and the order of
the consuming calls are part of the checked Clang trees. -/
namespace RegScript.RestrictedC

open CSource (Tree)

private def uint := "unsigned int"
private def ptr := "const uint8_t *"
private def dst := "uint8_t *"
private def entry := "Z16Entry"
private def bool := "_Bool"

private def load (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr LValueToRValue:{ty}" [x]
private def cast (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr IntegralCast:{ty}" [x]
private def decay (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr ArrayToPointerDecay:{ty}" [x]
private def qualify (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr NoOp:{ty}" [x]
private def asBool (x : Tree) : Tree := .node "ImplicitCastExpr IntegralToBoolean:_Bool" [x]
private def widen (narrow : Bool) (x : Tree) := if narrow then x else cast "size_t" x
private def zero (ty : String) : Tree := .node s!"ImplicitValueInitExpr:{ty}" []

private def call (name ret args : String) (params : List Tree) (sep := " ") : Tree :=
  .node ("CallExpr:" ++ ret) (
    .node s!"ImplicitCastExpr FunctionToPointerDecay:{ret}{sep}(*)({args})" [
      .node s!"DeclRefExpr FunctionDecl {name}:{ret}{sep}({args})" []] :: params)

private def parameter (name ty : String) : Tree := .node s!"ParmVarDecl {name}:{ty}" []
private def param (name ty : String) : Tree := .node s!"DeclRefExpr ParmVarDecl {name}:{ty}" []
private def arg (name ty : String) := load ty (param name ty)
private def ref (name ty : String) : Tree := .node s!"DeclRefExpr VarDecl {name}:{ty}" []
private def value (name : String) (ty := uint) := load ty (ref name ty)
private def member (x : Tree) (name ty : String) : Tree := .node s!"MemberExpr {name}:{ty}" [x]
private def read (x : Tree) (name : String) (ty := uint) := load ty (member x name ty)
private def index (ty : String) (x i : Tree) : Tree := .node s!"ArraySubscriptExpr:{ty}" [x, i]
private def addr (ty : String) (x : Tree) : Tree := .node s!"UnaryOperator &:{ty}" [x]
private def decl (name ty : String) (init : Tree) : Tree :=
  .node "DeclStmt" [.node s!"VarDecl {name}:{ty}" [init]]
private def uninit (name ty : String) : Tree := .node "DeclStmt" [.node s!"VarDecl {name}:{ty}" []]
private def compound (ty : String) (inits : List Tree) :=
  load ty (.node s!"CompoundLiteralExpr:{ty}" [.node s!"InitListExpr:{ty}" inits])

private def int (x : Nat) : Tree := .node s!"IntegerLiteral {x}:int" []
private def num (x : Nat) := cast uint (int x)
private def enumRef (name : String) : Tree := .node s!"DeclRefExpr EnumConstantDecl {name}:int" []
private def unaryNot (x : Tree) : Tree := .node "UnaryOperator !:int" [x]
private def test (op : String) (l r : Tree) : Tree := .node s!"BinaryOperator {op}:int" [l, r]
private def nat (op : String) (l r : Tree) : Tree := .node s!"BinaryOperator {op}:unsigned int" [l, r]
private def both := test "&&"
private def either := test "||"
private def ret (x : Tree) : Tree := .node "ReturnStmt" [x]
private def reject (condition : Tree) : Tree := .node "IfStmt" [condition, ret (asBool (int 0))]
private def countdown (name : String) (body : List Tree) : Tree :=
  .node "WhileStmt" [.node "UnaryOperator postfix --:unsigned int" [ref name uint],
    .node "CompoundStmt" body]

private def byte (name : String) :=
  load "uint8_t" (.node "UnaryOperator *:const uint8_t" [value name ptr])
private def input := param "in" "Input"
private def cursor := addr "Input *" input
private def atEnd := unaryNot (read input ".n" "size_t")
private def frame := arg "f" "Frame *"
private def out := arg "out" "Output *"
private def lit := addr "Literals *" (ref "lit" "Literals")
private def tape := read out "->tape" ptr
private def pos := read out "->pos"
private def take (src n : Tree) := call "take" ptr "Input *, size_t" [src, n] ""
private def takeBytes (n : Nat) := take cursor (cast "size_t" (int n))
private def emit (f n : Tree) :=
  call "emit_literals" bool "const Frame *, Output *, Literals *, unsigned int"
    [qualify "const Frame *" f, out, lit, n]

private def logAt (i : Tree) :=
  index uint (decay "unsigned int *" (member frame "->log" "unsigned int[3]")) i

private def cfgArray (p : TableProgram) (name : String) (get : SeqAlphabet → Nat) :=
  decl ("static " ++ name) "const unsigned int[3]" (.node "InitListExpr:const unsigned int[3]"
    [num (get p.ll), num (get p.off), num (get p.ml)])

private def defaultArray (a : SeqAlphabet) :=
  let name := match a.code with | .ll => "LL_DEFAULT" | .off => "OF_DEFAULT" | .ml => "ML_DEFAULT"
  decay "const int16_t *" (ref name s!"const int16_t[{a.code.distribution.length}]")

private def column (name : String) :=
  load uint (index "const unsigned int" (decay "const unsigned int *"
    (ref name "const unsigned int[3]")) (arg "type" uint))

def TableProgram.tree (p : TableProgram) : Tree :=
  let ty := arg "type" uint
  let mode := arg "mode" uint
  let src := arg "in" "Input *"
  let table := arg "table" "Z16Entry *"
  let log := value "log" "unsigned int *"
  let writeLog : Tree := .node "UnaryOperator *:unsigned int" [log]
  let defaults := load "const int16_t *" (index "const int16_t *const"
    (decay "const int16_t *const *" (ref "defaults" "const int16_t *const[3]")) ty)
  let symbol := byte "symbol"
  .node "FunctionDecl static sequence_table:_Bool (Frame *, Input *, Z16Entry *, unsigned int, unsigned int)" [
    parameter "f" "Frame *", parameter "in" "Input *", parameter "table" "Z16Entry *",
    parameter "type" uint, parameter "mode" uint, .node "CompoundStmt" [
      cfgArray p "alphabet" (·.symbols), cfgArray p "max_log" (·.maxLog),
      cfgArray p "default_log" (·.defaultLog), cfgArray p "sizes" (·.code.distribution.length),
      decl "static defaults" "const int16_t *const[3]" (.node "InitListExpr:const int16_t *const[3]"
        [defaultArray p.ll, defaultArray p.off, defaultArray p.ml]),
      decl "log" "unsigned int *" (addr "unsigned int *" (logAt ty)),
      .node "IfStmt" [test "==" mode (num p.reuse), ret (read frame "->have_sequences" bool)],
      .node "IfStmt" [test "==" mode (num p.custom), ret (call "read_fse" bool
        "Input *, Z16Entry *, unsigned int *, unsigned int, unsigned int"
        [src, table, log, column "max_log", column "alphabet"])],
      .node "IfStmt" [test "==" mode (num p.single), .node "CompoundStmt" [
        decl "symbol" ptr (take src (cast "size_t" (int 1))),
        reject (either (unaryNot (value "symbol" ptr)) (test ">=" (cast uint symbol) (column "alphabet"))),
        .node "BinaryOperator =:Z16Entry" [index entry table (int 0), compound entry
          [cast "uint16_t" (int 0), symbol, cast "uint8_t" (int 0)]],
        nat "=" writeLog (num 0)], .node "CompoundStmt" [
        nat "=" writeLog (column "default_log"),
        call "build_fse" "void" "Z16Entry *, unsigned int, const int16_t *, unsigned int"
          [table, load uint writeLog, defaults, column "sizes"]]],
      ret (asBool (int 1))]]

private def callCompressed (src limit : Tree) :=
  call "compressed_block" bool "Frame *, Input, Output *, unsigned int"
    [addr "Frame *" (ref "frame" "Frame"), src, out, limit]

private def blockIteration (p : BlockProgram) (narrow : Bool) : List Tree :=
  let header := value "header"
  let kind := value "kind"
  let size := value "size"
  let limit := value "limit"
  let data := value "payload" ptr
  let ptrP := value "p" ptr
  let high : Tree := .node "CStyleCastExpr IntegralCast:unsigned int" [
    load "uint8_t" (index "const uint8_t" ptrP (int 2))]
  let window := cast uint (enumRef "P2_WINDOW")
  let count : Tree := .node "ConditionalOperator:unsigned int" [
    test "==" kind (num p.repeatByte), num 1, size]
  [decl "p" ptr (takeBytes p.headerBytes), reject (unaryNot ptrP),
   decl "header" uint (nat "|" (call "le16" "uint32_t" ptr [ptrP]) (nat "<<" high (int 16))),
   decl "kind" uint (nat "&" (nat ">>" header (int p.tagShift)) (num p.tagMask)),
   decl "size" uint (nat ">>" header (int p.sizeShift)),
   reject (either (either (test "==" kind (num p.invalid)) (unaryNot size)) (test ">" size window)),
   decl "payload" ptr (take cursor (widen narrow count)), reject (unaryNot data),
   decl "limit" uint (call "smaller" uint "unsigned int, unsigned int"
     [window, nat "-" (read out "->size") pos]),
   .node "IfStmt" [test "==" kind (num p.compressed), .node "CompoundStmt" [
     reject (unaryNot (callCompressed (compound "Input" [data, widen narrow size]) limit))],
     .node "CompoundStmt" [
       decl "lit" "Literals" (.node "InitListExpr:Literals" [data, kind, size, zero "Bits[4]",
         zero uint, zero uint, zero uint]),
       reject (either (test ">" size limit) (unaryNot (emit (addr "Frame *" (ref "frame" "Frame")) size)))]],
   .node "IfStmt" [nat "&" header (num p.finalMask),
     ret (asBool (both atEnd (test "==" pos (read out "->size"))))]]

def BlockProgram.tree (p : BlockProgram) (narrow : Bool) : Tree :=
  let work := arg "work" "Z16Workspace *"
  let size := read out "->size"
  let (a, b, c) := p.recent
  let parsed := call "read_prefix" uint "Input *, const uint8_t **" [
    cursor, addr "const uint8_t **" (member out "->tape" ptr)]
  .node "FunctionDecl static decode:_Bool (Z16Workspace *, Input, Output *)" [
    parameter "work" "Z16Workspace *", parameter "in" "Input", parameter "out" "Output *",
    .node "CompoundStmt" [
      reject (either (either (either (unaryNot work) (unaryNot (read out "->base" dst)))
        (unaryNot size)) (test "!=" parsed size)),
      decl "frame" "Frame" (.node "InitListExpr:Frame" [work, zero uint, zero "unsigned int[3]",
        .node "InitListExpr:unsigned int[3]" [num a, num b, num c], zero bool]),
      .node "IfStmt" [unaryNot tape, ret (asBool (both (cast "int" (callCompressed (load "Input" input) size))
        (test "==" pos size)))],
      decl "blocks" uint (nat "+" (num 1) (nat "/" size (num p.bytesPerBlock))),
      countdown "blocks" (blockIteration p narrow), ret (asBool (int 0))]]

private def count := value "count"
private def limit := arg "limit" uint
private def room := value "room"
private def litLeft := read (ref "lit" "Literals") ".left"
private def bits := addr "Bits *" (ref "b" "Bits")
private def left := member (ref "b" "Bits") ".left" uint
private def word := ref "word" "uint64_t"
private def lookup := call "look" "uint64_t" "const Bits *" [qualify "const Bits *" bits]
private def field (width : Tree) :=
  call "field" uint "uint64_t *, unsigned int" [addr "uint64_t *" word, width]
private def spend (target n : Tree) : Tree :=
  .node "CompoundAssignOperator -=:unsigned int" [target, n]
private def refill : Tree := .node "BinaryOperator =:uint64_t" [word, lookup]

private def countSection (p : SequenceProgram) : List Tree :=
  let long := test "==" count (num p.longCount)
  let width : Tree := .node "ConditionalOperator:int" [long, int 2, int 1]
  let head := byte "head"
  let next := value "next" ptr
  let extended := nat "+" (.node s!"IntegerLiteral {p.bias}:unsigned int" [])
    (call "le16" "uint32_t" ptr [next])
  let medium := nat "+" (nat "<<" (nat "-" count (num p.firstExtended)) (int p.countShift))
    (cast uint (byte "next"))
  [uninit "lit" "Literals",
   reject (unaryNot (call "read_literals" bool "Frame *, Input *, unsigned int, Literals *"
    [frame, cursor, limit, lit])),
   decl "head" ptr (takeBytes 1), reject (unaryNot (value "head" ptr)),
   .node "IfStmt" [unaryNot head, ret (asBool (both (both atEnd litLeft) (cast "int" (emit frame litLeft))))],
   decl "count" uint (cast uint head),
   .node "IfStmt" [test ">=" count (num p.firstExtended), .node "CompoundStmt" [
     decl "next" ptr (take cursor (cast "size_t" width)), reject (unaryNot next),
     nat "=" (ref "count" uint) (.node "ConditionalOperator:unsigned int" [long, extended, medium])]],
   decl "room" uint (nat "-" limit litLeft),
   reject (either (unaryNot count) (test ">" count (nat "/" room (num p.minMatch))))]

private def workspace (name : String) (n : Nat) :=
  decay "Z16Entry *" (member (value "w" "Z16Workspace *") ("->" ++ name) s!"Z16Entry[{n}]")
private def lengths := workspace "lengths" 512
private def offsets := workspace "offsets" 256
private def matchesPtr := workspace "matches" 512
private def log (name : String) := load uint (logAt (enumRef name))
private def sum3 (order : SeqOrder) (op : Tree → Tree → Tree) (l o m : Tree) :=
  let (a, b, c) := order.arrange l o m
  op (op a b) c

private def initStates (p : SequenceProgram) (t : TableProgram) : List Tree :=
  let modes := cast "int" (byte "modes")
  let shifted := fun (a : SeqAlphabet) => test ">>" modes (int a.shift)
  let mask := fun (x : Tree) => test "&" x (int p.modeMask)
  let bad := either (unaryNot (value "modes" ptr)) (mask modes)
  let fail := fun (name : String) (target mode : Tree) => unaryNot (call "sequence_table" bool
    "Frame *, Input *, Z16Entry *, unsigned int, unsigned int"
    [frame, cursor, target, cast uint (enumRef name), cast uint mode])
  let start := sum3 p.initial (nat "+") (log "LL") (log "OF") (log "ML")
  [decl "w" "Z16Workspace *" (read frame "->work" "Z16Workspace *"), decl "modes" ptr (takeBytes 1),
   reject (either (either (either bad (fail "LL" lengths (shifted t.ll)))
     (fail "OF" offsets (mask (shifted t.off)))) (fail "ML" matchesPtr (mask (shifted t.ml)))),
   .node "BinaryOperator =:_Bool" [member frame "->have_sequences" bool, asBool (int 1)],
   uninit "b" "Bits", decl "start" uint start,
   reject (either (unaryNot (call "start_bits" bool "Bits *, Input" [bits, load "Input" input]))
     (test ">" (value "start") (load uint left))), decl "word" "uint64_t" lookup] ++
    p.initial.list (decl "ll" uint (field (log "LL"))) (decl "of" uint (field (log "OF")))
      (decl "ml" uint (field (log "ML"))) ++ [spend left (value "start")]

private def entryByte (e name : String) := read (ref e entry) ("." ++ name) "uint8_t"
private def symbol (e : String) := entryByte e "symbol"
private def lookupAt (name ty : String) (n : Nat) (e : String) :=
  load ty (index ("const " ++ ty) (decay ("const " ++ ty ++ " *")
    (ref name s!"const {ty}[{n}]")) (symbol e))
private def llBits := lookupAt "LL_BITS" "uint8_t" 36 "l"
private def mlBits := lookupAt "ML_BITS" "uint8_t" 53 "m"
private def used := value "used"
private def length := value "length"
private def matchLen := value "match"
private def widthSum (order : SeqOrder) (l o m : Tree) :=
  cast uint (sum3 order (test "+") (cast "int" l) (cast "int" o) (cast "int" m))

private def extraBits (p : SequenceProgram) : List Tree :=
  let get := fun (name i : String) (table : Tree) =>
    Tree.node s!"VarDecl {name}:Z16Entry" [load entry (index entry table (value i))]
  let offset := nat "+" (nat "<<" (.node "IntegerLiteral 1:unsigned int" []) (cast "int" (symbol "o")))
    (field (cast uint (symbol "o")))
  let len := nat "+" (lookupAt "LL_BASE" "uint32_t" 36 "l") (field (cast uint llBits))
  let n := nat "+" (lookupAt "ML_BASE" "uint32_t" 53 "m") (field (cast uint mlBits))
  [.node "DeclStmt" [get "l" "ll" lengths, get "o" "of" offsets, get "m" "ml" matchesPtr],
   reject (test ">" (cast "int" (symbol "o")) (int p.maxOffsetBits)), refill] ++
    p.extra.list (decl "length" uint len) (decl "offset" uint offset) (decl "match" uint n) ++ [
     decl "used" uint (widthSum p.extra llBits (symbol "o") mlBits),
     reject (either (either (test ">" used (load uint left)) (test ">" length litLeft))
       (test ">" matchLen room)), spend left used, spend (ref "room" uint) matchLen]

private def nextStates (p : SequenceProgram) : Tree :=
  let width := fun e => entryByte e "bits"
  let next := fun name e => nat "=" (ref name uint) (nat "+"
    (cast uint (read (ref e entry) ".base" "uint16_t")) (field (cast uint (width e))))
  let step := value "step"
  .node "IfStmt" [count, .node "CompoundStmt" ([
    decl "step" uint (widthSum p.transition (width "l") (width "o") (width "m")),
    reject (test ">" step (load uint left)),
    .node "IfStmt" [test ">" (nat "+" used step) (num p.wordBits), refill]] ++
    p.transition.list (next "ll" "l") (next "of" "o") (next "ml" "m") ++ [spend left step])]

private def emitCommand : List Tree :=
  let page := cast uint (enumRef "PAGE")
  let distance := value "distance"
  let here := value "here"
  let target := value "dst" dst
  let start := nat "+" here length
  let recent := decay "unsigned int *" (member frame "->recent" "unsigned int[3]")
  let resolved := call "resolve_offset" uint "unsigned int, _Bool, unsigned int *"
    [value "offset", asBool (unaryNot length), recent]
  let source : Tree := .node "ConditionalOperator:uint8_t *" [tape, read out "->current" dst, read out "->base" dst]
  let copy := call "copy_literals" bool "const Frame *, Literals *, uint8_t *, unsigned int"
    [qualify "const Frame *" frame, lit, target, length]
  let atMatch : Tree := .node "BinaryOperator +:uint8_t *" [target, length]
  let prev := qualify ptr (.node "BinaryOperator -:uint8_t *" [atMatch, distance])
  [decl "distance" uint resolved,
   decl "here" uint (.node "ConditionalOperator:unsigned int" [tape, nat "%" pos page, pos]),
   .node "IfStmt" [either (unaryNot tape)
     (both (both here (test "<=" (nat "+" start matchLen) page)) (test "<=" distance start)),
     .node "CompoundStmt" [
       decl "dst" dst (.node "BinaryOperator +:uint8_t *" [source, here]),
       reject (either (unaryNot distance) (test ">" distance start)),
       reject (both length (unaryNot copy)),
       call "copy_match" "void" "uint8_t *, const uint8_t *, unsigned int, unsigned int"
         [atMatch, prev, distance, matchLen],
       call "advance" "void" "Output *, unsigned int" [out, nat "+" length matchLen]],
     .node "CompoundStmt" [
       reject (both length (unaryNot (emit frame length))),
       reject (unaryNot (call "emit_paged_match" bool "Output *, unsigned int, unsigned int"
         [out, distance, matchLen]))]]]

def SequenceProgram.tree (p : SequenceProgram) (t : TableProgram) : Tree :=
  .node "FunctionDecl static compressed_block:_Bool (Frame *, Input, Output *, unsigned int)" [
    parameter "f" "Frame *", parameter "in" "Input", parameter "out" "Output *", parameter "limit" uint,
    .node "CompoundStmt" (countSection p ++ initStates p t ++ [
      countdown "count" (extraBits p ++ [nextStates p] ++ emitCommand),
      ret (asBool (both (test "==" (load uint left) (num 0)) (cast "int" (emit frame litLeft))))])]

end RegScript.RestrictedC
