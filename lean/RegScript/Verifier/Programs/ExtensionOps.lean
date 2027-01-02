import RegScript.Verifier.Printer
import RegScript.Verifier.Programs.Reader

/-! Generated post-header scan and hash operations. The scanner reads
selector bytes structurally. Operand values are resolved only on execution. -/
namespace RegScript.RestrictedC.Verifier.ExtensionOps

private def machine := "Machine *"
private def reader := "Reader *"
private def span := "RsSpan"
private def m := Expr.load (.param "m" machine)
private def r := Expr.load (.param "r" reader)
private def dst := Expr.load (.param "dst" u)
private def scan := Expr.load (.param "scan" b)
private def c (n : Nat) : Expr := .convert .integral sz (.num n)
private def int (x : Expr) := Expr.convert .integral i x
private def val (name ty : String) := Expr.load (.var name ty)
private def address (name ty : String) := Expr.unary "&" (ty ++ " *") (.var name ty)
private def call (name result : String) (types : List String) (args : List Expr) :=
  let sig := "(" ++ String.intercalate ", " types ++ ")"
  Expr.call result (.convert .function (result ++ " (*)" ++ sig) (.fn name (result ++ " " ++ sig))) args
private def read (name : String) :=
  call "rs_byte" b [reader, "uint8_t *"] [r, address name w8]
private def take (n : Expr) :=
  call "rs_take" b [reader, sz, "RsSpan *"] [r, .convert .integral sz n, .convert .nullPtr "RsSpan *" .null]
private def requireRead (x : Expr) : Stmt :=
  .branch (.unary "!" i x) (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent
private def outcome (x : Expr) := Stmt.ret (.convert .integral "Outcome"
  (.cond i (int x) (.enumVal "COMPLETE") (.enumVal "INVALID")))
private def handler (name : String) (args : List Expr) :=
  call name b (machine :: reader :: args.map Expr.ty) (m :: r :: args)
private def choose (parse run : Expr) := Stmt.eval (.op "=" b (.var "ok" b)
  (.convert .truth b (.cond i (int scan) parse (int run))))

def extension : Program :=
  let field := val "field" w8
  let readField := requireRead (read "field")
  let trimSize := Expr.cond i (.op "&" i (int field) (.num 128)) (.num 0) (.num 2)
  let indexed := Expr.op "&&" i (.op ">=" i (int field) (.enumVal "RS_TX_INPUT_LEAFHASH"))
    (.op "<=" i (int field) (.enumVal "RS_TX_OUTPUT_SCRIPT"))
  let indexSize := Expr.cond i (int (val "indexed" b)) (.num 1) (.num 0)
  let vector := fun (kind name : String) => Stmt.branch
    (.op "==" i (.op ">>" i (int (.load (.param "op" w8))) (.num 4)) (.enumVal kind))
    (outcome (handler name [dst, scan])) .absent
  let fail := Stmt.ret (.convert .integral "Outcome" (.enumVal "INVALID"))
  ⟨"rs_extension", "Outcome", "", [.named "m" machine, .named "r" reader, .named "op" w8,
    .named "dst" u, .named "scan" b], .block [
    .declare [.named "field" w8], .declare [.named "ok" b],
    vector "OP_HASH" "stream_sha256", vector "OP_JOIN" "stream_join",
    .branch (.op "==" i (.op ">>" i (int (.load (.param "op" w8))) (.num 4)) (.num 4))
      (.block [
        .eval (.op "=" w8 (.var "field" w8) (.convert .integral w8
          (.op "&" i (int (.load (.param "op" w8))) (.num 15)))),
        .branch (.op ">" i (int field) (.enumVal "RS_TX_FEE"))
          (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,
        .declare [.initialized "indexed" b (.convert .truth b indexed)],
        .ret (.convert .integral "Outcome" (.cond i
          (.group (.cond i (int scan) (int (take indexSize))
            (int (handler "txget" [dst,.convert .integral u field,val "indexed" b]))))
          (.enumVal "COMPLETE") (.enumVal "INVALID")))]) .absent,
    .switch (.cast .integral u (.load (.param "op" w8))) (.block [
      .label (.hex 0x5f) readField,
      choose (int (take trimSize)) (handler "trim" [.convert .integral u field]), .stop,
      .label (.hex 0xcf) (choose (int (take (.num 2))) (handler "loadpath" [])), .stop,
      .label (.hex 0x32) (.branch (.op ">=" i dst (.convert .integral u (.enumVal "RS_REGISTERS")))
        fail .absent),
      choose (int (take (.num 3))) (handler "tapbranch" [dst]), .stop, .fallback fail]),
    outcome (val "ok" b)]⟩

private def write (x : Expr) := call "rs_write_value" b [machine, u, span] [m, dst, x]
private def initial (index : Expr) := Expr.init span [
  .convert .array "const uint8_t *" (.index "const uint8_t[40]"
    (.convert .array "const uint8_t (*)[40]" (.var "initial_states" "const uint8_t[7][40]")) index), c 40]

def specstr : Program :=
  let index := Expr.op "-" w64 (.load (.param "id" w64)) (.convert .integral w64 (.num 16))
  ⟨"rs_initial_state", "Outcome", "", [.named "m" machine, .named "dst" u,
    .named "id" w64, .named "scan" b], .block [
    .branch scan (.ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))) .absent,
    outcome (write (.load (.literal span (initial index))))]⟩

private def parts (name : String) (n : Nat) :=
  Expr.convert .array "RsSpan *" (.var name s!"RsSpan[{n}]")
private def out := Expr.convert .array "uint8_t *" (.var "out" "uint8_t[103]")
private def outDecl := Stmt.declare [{name := "out", ty := "uint8_t[103]", bound := some "103"}]
private def bytes (n : Expr) := Expr.load (.literal span (.init span [.convert .noop "const uint8_t *" out, n]))
private def resume (state input count final : Expr) :=
  call "rs_sha256_resume" sz [span,"const RsSpan *",sz,b,b,"uint8_t *"]
    [state,.convert .noop "const RsSpan *" input,count,final,.convert .truth b .no,out]
private def counter (name : String) := Expr.dot name w32 (.arrow "result" "RsResult" m)
private def debit (amount : Expr) := call "debit" b [machine,sz] [m,amount]
private def units (n : Expr) (width : Nat) := call "units" sz [sz,sz] [n,c width]
private def reject (e : Expr) := Stmt.branch e (.ret (.convert .truth b .no)) .absent
private def args := [Binding.named "m" machine, .named "r" reader, .named "dst" u]
private def len (x : Expr) := Expr.load (.dot "len" sz x)
private def bad (e : Expr) := Expr.unary "!" i e
private def any (x : Expr) (xs : List Expr) := xs.foldl (Expr.op "||" i) x

private def fieldsTy := "StreamFields"
private def fields := Expr.var "fields" fieldsTy
private def field (name : String) (ty := w8) := Expr.load (.dot name ty fields)
private def streamArgs := args ++ [.named "scan" b]
private def ok := Stmt.ret (.convert .truth b .yes)
private def byteField (x : Expr) := Expr.convert .integral w8 x
private def flag (x : Expr) := Expr.convert .truth b x

/-- The same header decoder delimits a skipped instruction and the one
being executed. Short counts are canonical for both state forms. -/
def streamFields : Program :=
  let f := Expr.load (.param "fields" "StreamFields *")
  let member := fun name => Expr.arrow name w8 f
  let set := fun name rhs => Stmt.eval (.op "=" w8 (member name) (byteField rhs))
  let framed := fun x => Stmt.eval (.op "=" b (.arrow "framed" b f) (flag x))
  let readInto := fun name => call "rs_byte" b [reader,"uint8_t *"]
    [r, .unary "&" "uint8_t *" (member name)]
  let code := int (val "code" w8)
  let mode := int (.load (member "mode"))
  let count := int (.load (member "count"))
  let width := int (.load (member "width"))
  ⟨"stream_fields", b, "static ", [.named "r" reader,.named "fields" "StreamFields *"], .block [
    .declare [.named "code" w8],
    reject (bad (read "code")),
    set "width" (.op "+" i (.group (.op "&" i code (.num 31))) (.num 1)),
    set "count" (.op ">>" i code (.num 5)),
    set "mode" (.hex 0xa0), framed .no,
    .branch (.load (member "count")) ok .absent,
    reject (.op "||" i (bad (read "code")) (.op ">" i code (.hex 0xc7))),
    framed (.op ">=" i code (.hex 0x80)),
    .branch (.op "||" i (.op "==" i code (.num 0))
      (.group (.op "&&" i (.op ">=" i code (.num 8)) (.op "<=" i code (.hex 0xc0)))))
      (.block [set "count" (.op "&" i code (.num 127)),ok]) .absent,
    .comment "Only the implicit form may finalize from the literal IV.",
    reject (any (bad (readInto "mode")) [.op "==" i mode (.hex 0xa0),
      .group (.op "&&" i (.op "<" i mode (.hex 0x80)) (.op "!=" i width (.num 1)))]),
    set "count" (.op "-" i (.group (.op "&" i code (.num 7))) (.num 1)),
    .branch (.op "==" i count (.num 6)) (.block [
      reject (.op "||" i (bad (readInto "count")) (.op "<" i count (.num 6)))]) .absent,
    ok]⟩

private def eachPart (body : Expr → Stmt) : Stmt :=
  let j := Expr.var "i" sz
  .forLoop (.declare [.initialized "i" sz (c 0)]) (.op "<" i (.load j) (val "count" sz))
    (.unary "++" sz j) (body (.index span (parts "parts" 64) (.load j)))

def streamJoin : Program :=
  let code := int (val "code" w8)
  let q := Expr.op "&" i code (.num 127)
  let scalar := Expr.op "&&" i
    (.op "&&" i (.op "==" i code (.num 1)) (.op "<" i (.load (.arrow "pos" sz r))
      (len (.arrow "bytes" span r))))
    (.op "<" i (int (ProgramReader.peek r)) (.hex 0x80))
  let vector := call "rs_segment_list" b [machine,reader,"RsSpan *","size_t *",u]
    [m,r,parts "parts" 64,address "count" sz,.convert .integral u q]
  let total := Expr.var "total" sz
  let atPos := Expr.var "offset" sz
  let buf := Expr.convert .array "uint8_t *" (.var "out" "uint8_t[520]")
  let ptr := Expr.op "+" "uint8_t *" buf (.load atPos)
  let framed := val "framed" b
  let copy := fun part => Expr.call "void *"
    (.convert .function "void *(*)(void *, const void *, unsigned long)"
      (.fn "memcpy" "void *(void *, const void *, unsigned long)"))
    [.convert .bit "void *" ptr,.convert .bit "const void *" (.load (.dot "data" "const uint8_t *" part)),len part]
  ⟨"stream_join", b, "static ", streamArgs, .block [
    .declare [.named "code" w8],
    reject (bad (read "code")),
    .branch scan (.ret (take q)) .absent,
    .branch scalar (.ret (call "rs_policy_op" b [machine,reader,u,u]
      [m,r,.convert .integral u (.enumVal "P_MOVE"),dst])) .absent,
    .declare [{name := "parts",ty := "RsSpan[64]",bound := some "64"}],
    .declare [.named "count" sz],
    reject (bad vector),
    .declare [.initialized "framed" b (flag (.op ">=" i code (.hex 0x80)))],
    .declare [.initialized "total" sz (.cond sz (int framed) (.op "*" sz (c 8) (val "count" sz)) (c 0))],
    eachPart fun part => .eval (.update "+=" sz sz total (len part)),
    reject (.op "||" i (.op ">" i (.load total) (.convert .integral sz (.enumVal "RS_VALUE_BYTES")))
      (bad (debit (units (.load total) 8)))),
    .declare [{name := "out",ty := "uint8_t[520]",bound := some "520"}],
    .declare [.initialized "offset" sz (c 0)],
    eachPart fun part => .block [
      .branch framed (.block [
        .eval (call "rs_frame_length" "void" ["uint8_t *",sz] [ptr,len part]),
        .eval (.update "+=" sz sz atPos (c 8))]) .absent,
      .branch (len part) (.eval (copy part)) .absent,
      .eval (.update "+=" sz sz atPos (len part))],
    .ret (write (.load (.literal span (.init span [.convert .noop "const uint8_t *" buf,.load total]))))]⟩

def stream : Program :=
  let selector := Expr.op "&" i (int (field "mode")) (.num 127)
  let state := Expr.var "state" span
  let data := parts "parts" 64
  let source := call "rs_source" b [machine,w8,"RsSpan *"]
    [m,byteField selector,address "state" span]
  let deferred := Expr.convert .array "uint8_t *" (.var "deferred" "uint8_t[64]")
  let vector := call "rs_stream_segments" b [machine,reader,u,"RsSpan *","size_t *","uint8_t *"]
    [m,r,.convert .integral u (field "count"),data,address "count" sz,deferred]
  let count := val "count" sz
  let finish := val "finish" b
  let n := Expr.var "n" sz
  let blocks := val "blocks" sz
  ⟨"stream_sha256", b, "static ", streamArgs, .block [
    .declare [.named "fields" fieldsTy],
    reject (bad (call "stream_fields" b [reader,"StreamFields *"] [r,address "fields" fieldsTy])),
    .branch scan (.ret (take (field "count"))) .absent,
    .declare [.initialized "state" span (initial (.num 0))],
    .branch (.op "!=" i (.group selector) (.hex 0x20)) (.block [
      reject (any (bad source) [.op "<" i (len state) (c 40), .op ">" i (len state) (c 103)])]) .absent,
    .declare [{name := "parts",ty := "RsSpan[64]",bound := some "64"}],
    .declare [{name := "deferred", ty := "uint8_t[64]", bound := some "64"}],
    .declare [.named "count" sz],
    reject (bad vector),
    .declare [.initialized "n" sz (.op "-" sz (len state) (c 40))],
    .branch (field "framed" b) (.eval (.update "+=" sz sz n (.op "*" sz (c 8) count))) .absent,
    eachPart fun part => .eval (.update "+=" sz sz n (len part)),
    .declare [.initialized "finish" b (flag (.op ">=" i (int (field "mode")) (.hex 0x80)))],
    .declare [.initialized "blocks" sz (.cond sz (int finish)
      (units (.op "+" sz (.load n) (c 9)) 64) (.op "/" sz (.load n) (c 64)))],
    reject (bad (debit (.op "+" sz (units count 8) blocks))),
    outDecl, .declare [.initialized "size" sz (call "resume_stream" sz
      [machine,span,"RsSpan *",sz,"uint8_t *",fieldsTy,"uint8_t *"]
      [m,.load state,data,count,deferred,.load fields,out])],
    reject (bad (val "size" sz)),
    .eval (.unary "++" w32 (counter "hash_calls")),
    .eval (.update "+=" w32 w32 (counter "hash_blocks") (.cast .integral w32 blocks)),
    .ret (write (bytes (.cond sz (int finish) (.convert .integral sz (field "width")) (val "size" sz))))]⟩

def tapbranch : Program :=
  let node := Expr.var "node" span
  let count := val "count" w64
  let depth := val "depth" w32
  let bank := val "bank" "DequeBank *"
  let live := Expr.arrow "count" w32 bank
  let head := Expr.arrow "first" w32 bank
  let first := Expr.var "first" w32
  let j := Expr.var "i" u
  let arena := Expr.load (.arrow "arena" "uint8_t *" (.load (.arrow "deques" "Deques *" m)))
  let slot := Expr.op "+" "uint8_t *" (.op "+" "uint8_t *" arena (.load (.arrow "offset" w32 bank)))
    (.op "*" w32 (.convert .integral w32 (.num 32)) (.load first))
  let ptr := fun x => Expr.convert .bit "const void *" (.load (.dot "data" "const uint8_t *" x))
  let sibling := Expr.var "sibling" span
  let cmp := call "memcmp" i ["const void *","const void *","unsigned long"]
    [ptr node, ptr sibling, .convert .integral "unsigned long" (.num 32)]
  let which := fun a d => Expr.cond span (int (val "left" b)) (.load a) (.load d)
  let parent := resume (val "tag" span) (parts "pair" 2) (c 2) (.convert .truth b .yes)
  let n := Expr.cast .integral sz depth
  let fee := Expr.op "+" sz (.op "+" sz (c 1) (units (.op "+" sz (c 2) n) 8))
    (.convert .integral sz (.op "*" w32 (.convert .integral w32 (.num 4)) depth))
  ⟨"tapbranch", b, "static ", args, .block [
    .declare [.named "node" span], .declare [.named "id" w8], .declare [.named "count" w64],
    reject (any (bad (call "rs_operand" b [machine,reader,"RsSpan *"] [m,r,address "node" span]))
      [.op "!=" i (len node) (c 32), bad (read "id"),
       bad (call "rs_extension_word" b [machine,reader,"uint64_t *"] [m,r,address "count" w64])]),
    .declare [.initialized "bank" "DequeBank *" (.call "DequeBank *"
      (.convert .function "DequeBank *(*)(Machine *, unsigned int)"
        (.fn "hash_bank" "DequeBank *(Machine *, unsigned int)")) [m,.convert .integral u (val "id" w8)])],
    reject (any (bad bank) [.op ">" i count (.convert .integral w64 (.num 128)),
      .op ">" i count (.convert .integral w64 (.load live))]),
    .declare [.initialized "depth" w32 (.cast .integral w32 count)],
    reject (bad (debit fee)),
    .comment "The saved TapBranch prefix still counts as a logical block per parent.",
    .declare [.initialized "tag" span (initial (.num 2))],
    outDecl, .declare [.initialized "first" w32 (.load head)],
    .forLoop (.declare [.initialized "i" u (.convert .integral u (.num 0))])
      (.op "<" i (.load j) depth) (.unary "++" u j) (.block [
        .declare [.initialized "sibling" span (.init span [.convert .noop "const uint8_t *" slot,c 32])],
        .declare [.initialized "left" b (.convert .truth b (.op "<=" i cmp (.num 0)))],
        .declare [{name := "pair", ty := "RsSpan[2]", bound := some "2", init := some (.init "RsSpan[2]" [which node sibling, which sibling node])}],
        reject (.op "!=" i parent (c 32)), .eval (.op "=" span node (bytes (c 32))),
        .branch (.op "==" i (.unary "++" w32 first) (.load (.arrow "capacity" w32 bank)))
          (.eval (.op "=" w32 first (.convert .integral w32 (.num 0)))) .absent]),
    .eval (.update "-=" w32 w32 live depth),
    .eval (.op "=" w32 head (.cond w32 (.load live) (.load first) (.convert .integral w32 (.num 0)))),
    .eval (.update "+=" w32 w32 (counter "hash_calls") depth),
    .eval (.update "+=" w32 w32 (counter "hash_blocks")
      (.op "*" w32 (.convert .integral w32 (.num 3)) depth)),
    .ret (write (.load node))]⟩

/-- The short state byte supplies the prefix count. Both layouts pass the
same expanded segments to pricing and hashing. -/
def chainInputs : List Stmt :=
  let source := fun code name => call "rs_source" b [machine,w8,"RsSpan *"]
    [m,code,address name span]
  let src := val "src" w8
  let digit := val "digit" w8
  let index := Expr.load (.arrow "ordinal" w8 m)
  let w := Expr.load (.arrow "w" "RsWorkspace *" m)
  let external := Expr.load (.arrow "external" "const RsExternalCells *" w)
  let raw := Expr.var "start_bytes" span
  let ptr := Expr.load (.dot "data" "const uint8_t *" raw)
  let selected := Expr.convert .unqual w8 (.index "const uint8_t" ptr index)
  let width := Expr.op "+" i (.num 1) (.group (.op "&" i (int (val "widths" w8)) (.num 31)))
  let witness := call "rs_take" b [reader,sz,"RsSpan *"]
    [.unary "&" reader (.arrow "stream" "Reader" m),.convert .integral sz width,address "state" span]
  let scalar := call "read_integer" b [span,"uint64_t *"] [.load raw,address "start" w64]
  let indexed := Expr.op "&&" i (.op ">=" i (int digit) (.hex 0x31)) (.op "<=" i (int digit) (.hex 0x3f))
  let byteSource := source (byteField (.op "-" i (int digit) (.hex 0x31))) "start_bytes"
  let count := Expr.var "selectors" w8
  let vector := call "rs_segment_list" b [machine,reader,"RsSpan *","size_t *",u]
    [m,r,parts "parts" 64,address "count" sz,.convert .integral u (.load count)]
  [.declare [.named "src" w8,.named "digit" w8],
   reject (any (bad (read "src")) [bad (read "digit"),bad (read "end"),bad (read "widths")]),
   .declare [.named "selectors" w8],
   .branch (.op "&&" i (.op ">=" i (int src) (.hex 0x80)) (.op "<" i (int src) (.hex 0xf0)))
     (.block [
       .eval (.op "=" w8 count (byteField (.op "&" i (.group (.op ">>" i (int src) (.num 4))) (.num 7)))),
       .eval (.op "=" w8 (.var "src" w8) (byteField (.cond i
         (.op "==" i (.group (.op "&" i (int src) (.num 15))) (.num 15)) (.hex 0xff)
         (.op "&" i (int src) (.num 15)))))])
     (reject (.op "||" i (bad (read "selectors")) (.group (.op "&&" i
       (.op "<" i (int (.load count)) (.num 7)) (.group (.op "||" i
         (.op "<" i (int src) (.num 15)) (.op "==" i (int src) (.hex 0xff)))))))),
   .branch (.op "==" i (int src) (.hex 0xff))
     (.block [reject (bad witness)])
     (.block [reject (.op "||" i (bad (source src "state"))
       (.op ">" i (len (.var "state" span)) (c 32)))]),
   .branch indexed (.block [
     reject (any (bad (.load (.arrow "in_loop" b m))) [bad byteSource,
       .op ">=" i (.convert .integral sz index) (len raw)]),
     .eval (.op "=" w64 (.var "start" w64) (.convert .integral w64 selected)),
     .comment "The state fits inline. Release a fetched digit string before borrowing the prefix.",
     .branch external (.eval (.call "void"
       (.convert .unqual "void (*)(RsWorkspace *)"
         (.arrow "release_reads" "void (*const)(RsWorkspace *)" external)) [w])) .absent])
     (.block [reject (.op "||" i (bad (source digit "start_bytes")) (bad scalar))]),
   reject (bad vector)]

def programs := [specstr, streamFields, streamJoin, stream, tapbranch, extension]

end RegScript.RestrictedC.Verifier.ExtensionOps
