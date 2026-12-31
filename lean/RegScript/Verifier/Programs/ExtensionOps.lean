import RegScript.Verifier.IR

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
  let indexSize := Expr.cond i (.op ">=" i (int field) (.enumVal "RS_TX_INPUT_LEAFHASH"))
    (.num 1) (.num 0)
  let vector := Expr.op "&&" i (.op "&&" i (int (take (.num 1))) (int (read "field"))) (int (take field))
  let fail := Stmt.ret (.convert .integral "Outcome" (.enumVal "INVALID"))
  ⟨"rs_extension", "Outcome", "", [.named "m" machine, .named "r" reader, .named "op" w8,
    .named "dst" u, .named "scan" b], .block [
    .declare [.named "field" w8], .declare [.named "ok" b],
    .switch (.cast .integral u (.load (.param "op" w8))) (.block [
      .label (.hex 0x5f) readField,
      choose (int (take trimSize)) (handler "trim" [.convert .integral u field]), .stop,
      .label (.hex 0xcf) (choose (int (take (.num 2))) (handler "loadpath" [])), .stop,
      .label (.hex 0x30) readField,
      .branch (.op ">" i (int field) (.enumVal "RS_TX_OUTPUT_SCRIPT"))
        (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,
      choose (int (take indexSize)) (handler "txget" [dst, .convert .integral u field]), .stop,
      .label (.hex 0x31) (choose vector (handler "stream_sha256" [dst])), .stop,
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
  call "rs_sha256_resume" sz [span,"const RsSpan *",sz,b,"uint8_t *"]
    [state,.convert .noop "const RsSpan *" input,count,final,out]
private def counter (name : String) := Expr.dot name w32 (.arrow "result" "RsResult" m)
private def debit (amount : Expr) := call "debit" b [machine,sz] [m,amount]
private def units (n : Expr) (width : Nat) := call "units" sz [sz,sz] [n,c width]
private def reject (e : Expr) := Stmt.branch e (.ret (.convert .truth b .no)) .absent
private def args := [Binding.named "m" machine, .named "r" reader, .named "dst" u]
private def len (x : Expr) := Expr.load (.dot "len" sz x)
private def bad (e : Expr) := Expr.unary "!" i e
private def any (x : Expr) (xs : List Expr) := xs.foldl (Expr.op "||" i) x

def stream : Program :=
  let mode := int (val "mode" w8)
  let state := Expr.var "state" span
  let data := parts "parts" 64
  let source := call "rs_source" b [machine,w8,"RsSpan *"]
    [m,.convert .integral w8 (.op "&" i mode (.num 127)), address "state" span]
  let deferred := Expr.convert .array "uint8_t *" (.var "deferred" "uint8_t[64]")
  let vector := call "rs_stream_segments" b [machine,reader,"RsSpan *","size_t *","uint8_t *"]
    [m,r,data,address "count" sz,deferred]
  let count := val "count" sz
  let length := Expr.var "length" sz
  let j := Expr.var "i" sz
  let finish := val "finish" b
  let n := val "n" sz
  let blocks := val "blocks" sz
  ⟨"stream_sha256", b, "static ", args, .block [
    .declare [.named "mode" w8, {name := "deferred", ty := "uint8_t[64]", bound := some "64"}],
    .declare [.named "state" span, {name := "parts", ty := "RsSpan[64]", bound := some "64"}],
    .declare [.named "count" sz],
    reject (any (bad (read "mode")) [bad source, .op "<" i (len state) (c 40),
      .op ">" i (len state) (c 103), bad vector]),
    .declare [.initialized "length" sz (c 0)],
    .forLoop (.declare [.initialized "i" sz (c 0)]) (.op "<" i (.load j) count) (.unary "++" sz j)
      (.eval (.update "+=" sz sz length (len (.index span data (.load j))))),
    .declare [.initialized "finish" b (.convert .truth b
      (.op "!=" i (.group (.op "&" i mode (.num 128))) (.num 0)))],
    .declare [.initialized "n" sz (.op "+" sz (.op "-" sz (len state) (c 40)) (.load length))],
    .declare [.initialized "blocks" sz (.cond sz (int finish)
      (units (.op "+" sz n (c 9)) 64) (.op "/" sz n (c 64)))],
    reject (bad (debit (.op "+" sz (units count 8) blocks))),
    outDecl, .declare [.initialized "size" sz (call "resume_stream" sz
      [machine,span,"RsSpan *",sz,"uint8_t *",b,"uint8_t *"]
      [m,.load state,data,count,deferred,finish,out])],
    reject (bad (val "size" sz)),
    .eval (.unary "++" w32 (counter "hash_calls")),
    .eval (.update "+=" w32 w32 (counter "hash_blocks") (.cast .integral w32 blocks)),
    .ret (write (bytes (val "size" sz)))]⟩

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

def programs := [specstr, stream, tapbranch, extension]

end RegScript.RestrictedC.Verifier.ExtensionOps
