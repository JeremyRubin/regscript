import RegScript.EntropyTrees
import RegScript.LiteralPrograms

/-! Literal-section C trees. On some targets size_t is unsigned int, on
others uint64_t or another unsigned type. Only the corresponding implicit
casts and builtin memory function signatures vary. -/
namespace RegScript.RestrictedC
open CSource (Tree)
open DecoderTree

inductive SizeType where
  | uint | word | other

private def litMember (name : String) (ty := u) :=
  member ("->" ++ name) ty (param "lit" "Literals *")
private def kind := read u (litMember "kind")
private def left := read u (litMember "left")
private def plain := litMember "plain" ptr
private def available := litMember "available"
private def segmentField := litMember "segment"
private def cursors (streams : Nat) :=
  decay "Bits" (litMember "streams" s!"Bits[{streams}]")
private def huffman (frame : Tree) (workType : String) :=
  let work := read "Z16Workspace *" (member "->work" workType frame)
  decay "uint16_t" (member "->huffman" s!"uint16_t[{huffmanProgram.limit}]" work)
private def le16 (x : Tree) := call "uint32_t" "le16" ptr [x]
private def choice (cond yes no : Tree) : Tree :=
  .node "ConditionalOperator:unsigned int" [cond, yes, no]
private def bitCast (ty : String) (x : Tree) : Tree := .node s!"ImplicitCastExpr BitCast:{ty}" [x]

def LiteralProgram.tree (p : LiteralProgram) (abi : SizeType) : Tree :=
  let asSize := widen (match abi with | .uint => true | _ => false)
  let wordSize := match abi with | .word => id | _ => cast "size_t"
  let input := param "in" "Input *"
  let first := cast "int" (read "uint8_t" (atIndex "const uint8_t" (read ptr (member "->p" ptr input)) (lit 0)))
  let format := var "format"
  let bytes := var "bytes"
  let data := var "p" ptr
  let getData := decl "p" ptr [takeBytes input (asSize bytes)]
  let byte := fun i => read "uint8_t" (atIndex "const uint8_t" data (lit i))
  let tooLong := test ">" left (param "limit")
  let nullPtr := bitCast ptr (.node "CStyleCastExpr NullToPointer:void *" [lit 0])
  let raw := block [
    decl "bytes" u [choice (bin "&" format (uint 1))
      (bin "/" (bin "+" format (uint p.rawBias)) (uint p.rawScale)) (uint 1)],
    getData, reject (neg data),
    bin "=" (litMember "left") (.node "ConditionalOperator:uint32_t" [
      test "==" bytes (uint 1), cast "uint32_t" (test ">>" (cast "int" (byte 0)) (lit p.shortShift)),
      binary ">>" "uint32_t" (le16 data) (lit p.headerBits)]),
    .node "IfStmt" [test "==" bytes (uint 3),
      update "|=" u (litMember "left") (bin "<<" (asType u (byte 2)) (lit p.highShift))],
    reject tooLong,
    binary "=" ptr plain (takeBytes input (asSize (choice kind (uint 1) left))),
    retBool (test "!=" (read ptr plain) nullPtr)]
  let hi := fun i => binary "<<" "uint64_t" (asType "uint64_t" (byte i)) (lit (8*i))
  let append := fun i => update "|=" "uint64_t" (storage "sizes" "uint64_t") (hi i)
  let sizes := binary ">>" "uint64_t" (var "sizes" "uint64_t")
  let width := var "width"
  let frame := param "f" "Frame *"
  let log := member "->huff_log" u frame
  let payload := unary "&" "Input *" (storage "payload" "Input")
  let table := call "_Bool" "read_huffman" "Input *, uint16_t *, unsigned int *"
    [payload, huffman frame "Z16Workspace *", unary "&" "unsigned int *" log]
  let setSize := fun x => bin "=" available (bin "=" segmentField x)
  let streams := cursors p.streams
  let part := fun i name => start (unary "&" "Bits *" (atIndex "Bits" streams i)) (var name "Input")
  let jump := var "jump" ptr
  let splitStreams := countLoop (uint p.jumps) (block [
    decl "n" u [le16 (binary "+" ptr jump (bin "*" (uint p.jumpWidth) (var "i")))],
    subInput "part" payload (asSize (var "n")),
    reject (test "||" (missing "part") (neg (part (var "i") "part")))])
  let tailLeft := read u (member ".left" u (atIndex "Bits" streams (lit p.jumps)))
  .node "FunctionDecl static read_literals:_Bool (Frame *, Input *, unsigned int, Literals *)" [
    .node "ParmVarDecl f:Frame *" [], .node "ParmVarDecl in:Input *" [],
    .node "ParmVarDecl limit:unsigned int" [], .node "ParmVarDecl lit:Literals *" [], block [
      reject (neg (read "size_t" (member "->n" "size_t" input))),
      decl "format" u [cast u (test "&" (test ">>" first (lit p.kindBits)) (lit p.formatMask))],
      bin "=" (litMember "kind") (cast u (test "&" first (lit p.kindMask))),
      .node "IfStmt" [test "<=" kind (uint p.repeated), raw],
      decl "bytes" u [choice (test "<" format (uint p.wideAt)) (uint p.shortBytes)
        (bin "+" format (uint p.wideBias))],
      decl "width" u [bin "-" (bin "*" (uint 4) bytes) (uint p.halfHeader)],
      getData, reject (neg data),
      decl "sizes" "uint64_t" [binary "|" "uint64_t" (cast "uint64_t" (le16 data)) (hi 2)],
      .node "IfStmt" [test ">=" bytes (uint 4), append 3],
      .node "IfStmt" [test "==" bytes (uint 5), append 4],
      bin "=" (litMember "left") (bin "&" (asType u (sizes (lit p.headerBits)))
        (bin "-" (bin "<<" (unsignedLit 1) width) (uint 1))),
      reject (test "||" (neg left) tooLong),
      decl "size" "size_t" [wordSize (sizes (bin "+" width (uint p.headerBits)))],
      subInput "payload" input (var "size" "size_t"), reject (missing "payload"),
      reject (test "&&" (test "==" kind (uint p.fresh)) (neg table)), reject (neg (read u log)),
      bin "=" (litMember "stream") (uint 0),
      .node "IfStmt" [neg format, block [setSize left, .node "ReturnStmt" [start streams (var "payload" "Input")]]],
      decl "jump" ptr [takeBytes payload (cast "size_t" (lit p.jumpBytes))],
      reject (test "||" (neg jump) (test "<" left (uint p.jumpBytes))),
      setSize (bin "/" (bin "+" left (uint p.jumps)) (uint p.streams)), splitStreams,
      retBool (test "&&" (cast "int" (part (lit p.jumps) "payload"))
        (test "||" (test ">" left (bin "*" (uint p.jumps) (read u segmentField))) (neg tailLeft)))]]

def LiteralCopy.tree (p : LiteralCopy) (narrow : Bool) : Tree :=
  let n := param "n"
  let sizeType := if narrow then u else "unsigned long"
  let size := if narrow then n else cast sizeType n
  let dst := param "dst" "uint8_t *"
  let src := read ptr plain
  let byte := read "uint8_t" (unary "*" "const uint8_t" src)
  let raw := block [
    .node "IfStmt" [test "==" n (uint 1), binary "=" "uint8_t" (unary "*" "uint8_t" dst) byte,
      call "void *" "memcpy" s!"void *, const void *, {sizeType}"
        [bitCast "void *" dst, bitCast "const void *" src, size] ""],
    update "+=" ptr plain n, update "-=" u (litMember "left") n]
  let repeated := block [
    call "void *" "memset" s!"void *, int, {sizeType}" [bitCast "void *" dst, cast "int" byte, size] "",
    update "-=" u (litMember "left") n]
  let smaller := fun a b => call u "smaller" "unsigned int, unsigned int" [a,b]
  let frame := param "f" "const Frame *"
  let log := read u (member "->huff_log" "const unsigned int" frame)
  let table := huffman frame "Z16Workspace *const"
  let index := binary ">>" "uint64_t" (var "word" "uint64_t") (bin "-" (uint p.wordBits) log)
  let entry := cast "int" (var "entry" "uint16_t")
  let next := unary "postfix ++" "uint8_t *" (arg "dst" "uint8_t *")
  let decode := block [
    decl "entry" "uint16_t" [read "uint16_t" (atIndex "uint16_t" table index)],
    binary "=" "uint8_t" (unary "*" "uint8_t" next)
      (asType "uint8_t" (test ">>" entry (lit huffmanProgram.symbolShift))),
    decl "width" u [cast u (test "&" entry (lit huffmanProgram.widthMask))],
    update "<<=" "uint64_t" (storage "word" "uint64_t") (var "width"),
    update "+=" u (storage "used") (var "width")]
  let b := var "b" "Bits *"
  let bits := member "->left" u b
  let count := var "count"
  let chunks := block [
    decl "word" "uint64_t" [lookBits b],
    .node "DeclStmt" [.node "VarDecl used:unsigned int" [uint 0],
      .node "VarDecl chunk:unsigned int" [smaller (uint p.chunk) count]],
    update "-=" u (storage "count") (var "chunk"),
    .node "WhileStmt" [unary "postfix --" u (storage "chunk"), decode],
    reject (test ">" (var "used") (read u bits)), update "-=" u bits (var "used")]
  let stream := litMember "stream"
  let coded := block [
    decl "b" "Bits *" [unary "&" "Bits *" (atIndex "Bits" (cursors zstdLiteralProgram.streams) (read u stream))],
    decl "count" u [smaller n (read u available)],
    update "-=" u available count, update "-=" u (litMember "left") count, update "-=" u (arg "n") count,
    .node "WhileStmt" [count, chunks],
    .node "IfStmt" [neg (read u available), block [
      reject (read u bits), unary "++" u stream, bin "=" available (smaller (read u segmentField) left)]]]
  .node "FunctionDecl static inline copy_literals:_Bool (const Frame *, Literals *, uint8_t *, unsigned int)" [
    .node "ParmVarDecl f:const Frame *" [], .node "ParmVarDecl lit:Literals *" [],
    .node "ParmVarDecl dst:uint8_t *" [], .node "ParmVarDecl n:unsigned int" [], block [
      .node "IfStmt" [test "==" kind (uint 0), raw,
        .node "IfStmt" [test "==" kind (uint zstdLiteralProgram.repeated), repeated,
          block [.node "WhileStmt" [n, coded]]]], ret true], .node "AlwaysInlineAttr" []]

end RegScript.RestrictedC
