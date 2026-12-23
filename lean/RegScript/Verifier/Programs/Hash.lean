import RegScript.Verifier.Programs.HashSpec
import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Hash

private def callBlocks : Expr :=
  (.convert .function "size_t (*)(size_t)" (.fn "blocks" "size_t (size_t)"))
private def callChain : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "chain" "_Bool (Machine *, Reader *, unsigned int)"))
private def callChainWork : Expr :=
  (.convert .function "size_t (*)(size_t, size_t, unsigned int, unsigned int, unsigned int)"
    (.fn "chain_work" "size_t (size_t, size_t, unsigned int, unsigned int, unsigned int)"))
private def callDebit : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
private def callDeclaredChainWork : Expr :=
  (.convert .function "size_t (*)(size_t, size_t, unsigned int, unsigned int, unsigned int)"
    (.fn "declared_chain_work" "size_t (size_t, size_t, unsigned int, unsigned int, unsigned int)"))
private def callDeclaredPathWork : Expr :=
  (.convert .function "size_t (*)(size_t, unsigned int, unsigned int)"
    (.fn "declared_path_work" "size_t (size_t, unsigned int, unsigned int)"))
private def callDigest : Expr :=
  (.convert .function "_Bool (*)(Machine *, RsHash, const RsSpan *, size_t, uint8_t *)"
    (.fn "digest" "_Bool (Machine *, RsHash, const RsSpan *, size_t, uint8_t *)"))
private def callDigestChain : Expr :=
  (.convert .function "_Bool (*)(Machine *, RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"
    (.fn "digest_chain" "_Bool (Machine *, RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"))
private def callHashVector : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "hash_vector" "_Bool (Machine *, Reader *, unsigned int)"))
private def callMemcpy : Expr :=
  (.convert .function "void *(*)(void *, const void *, unsigned long)"
    (.fn "memcpy" "void *(void *, const void *, unsigned long)"))
private def callPath : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "path" "_Bool (Machine *, Reader *, unsigned int)"))
private def callPathBlocks : Expr :=
  (.convert .function "size_t (*)(size_t, unsigned int, unsigned int, unsigned int)"
    (.fn "path_blocks" "size_t (size_t, unsigned int, unsigned int, unsigned int)"))
private def callPathWork : Expr :=
  (.convert .function "size_t (*)(size_t, unsigned int, unsigned int)"
    (.fn "path_work" "size_t (size_t, unsigned int, unsigned int)"))
private def callPutBe : Expr :=
  (.convert .function "void (*)(uint8_t *, size_t, uint64_t)"
    (.fn "put_be" "void (uint8_t *, size_t, uint64_t)"))
private def callReadInteger : Expr :=
  (.convert .function "_Bool (*)(RsSpan, uint64_t *)"
    (.fn "read_integer" "_Bool (RsSpan, uint64_t *)"))
private def callRsByte : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
private def callRsOperand : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *)"
    (.fn "rs_operand" "_Bool (Machine *, Reader *, RsSpan *)"))
private def callRsSegments : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *, size_t *)"
    (.fn "rs_segments" "_Bool (Machine *, Reader *, RsSpan *, size_t *)"))
private def callRsSource : Expr :=
  (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
    (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)"))
private def callRsTake : Expr :=
  (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
    (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
private def callRsWriteValue : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
    (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
private def callTotalLength : Expr :=
  (.convert .function "size_t (*)(const RsSpan *, size_t)"
    (.fn "total_length" "size_t (const RsSpan *, size_t)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))
private def callVectorWork : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "vector_work" "size_t (size_t, size_t)"))

def totalLengthHandler (seed : Nat) : Program :=
  let vI : Expr := (.var "i" sz)
  let count : Expr := (.param "count" sz)
  let n : Expr := (.var "n" sz)
  let parts : Expr := (.param "parts" "const RsSpan *")
  ⟨"total_length", sz, "static ", [(.named "parts" "const RsSpan *"), (.named "count" sz)],
    (.block
      [
        (.declare [(.initialized "n" sz (.convert .integral sz (.num seed i)))]),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load count))
          (.unary "++" sz vI)
          (.eval
            (.update "+=" sz sz n
              (.convert .unqual sz
                (.dot "len" "const size_t" (.index "const RsSpan" (.load parts) (.load vI))))))),
        (.ret (.load n))])⟩

def totalLength : Program := totalLengthHandler 0

def digest : Program :=
  let m : Expr := (.param "m" "Machine *")
  let algorithm : Expr := (.param "algorithm" "RsHash")
  let parts : Expr := (.param "parts" "const RsSpan *")
  let count : Expr := (.param "count" sz)
  let vOut : Expr := (.param "out" "uint8_t *")
  ⟨"digest", b, "static ", [
      (.named "m" "Machine *"),
      (.named "algorithm" "RsHash"),
      (.named "parts" "const RsSpan *"),
      (.named "count" sz),
      (.named "out" "uint8_t *")],
    (.block
      [
        (.ret
          (.convert .truth b
            (.op "&&" i
              (.convert .unqual "_Bool (*)(void *, RsHash, const RsSpan *, size_t, uint8_t *)"
                (.arrow "digest" "_Bool (*const)(void *, RsHash, const RsSpan *, size_t, uint8_t *)"
                  (.load (.arrow "v" "const RsVerifier *" (.load m)))))
              (.convert .integral i
                (.call b
                  (.convert .unqual "_Bool (*)(void *, RsHash, const RsSpan *, size_t, uint8_t *)"
                    (.arrow "digest" "_Bool (*const)(void *, RsHash, const RsSpan *, size_t, uint8_t *)"
                      (.load (.arrow "v" "const RsVerifier *" (.load m)))))
                  [
                    (.convert .unqual "void *"
                      (.arrow "user" "void *const"
                        (.load (.arrow "v" "const RsVerifier *" (.load m))))),
                    (.load algorithm),
                    (.load parts),
                    (.load count),
                    (.load vOut)])))))])⟩

def hashVectorHandler (maxWidth maxBytes : Nat) : Program :=
  let r : Expr := (.param "r" "Reader *")
  let width : Expr := (.var "width" w8)
  let m : Expr := (.param "m" "Machine *")
  let parts : Expr := (.var "parts" "RsSpan[64]")
  let count : Expr := (.var "count" sz)
  let length : Expr := (.var "length" sz)
  let vOut : Expr := (.var "out" "uint8_t[32]")
  let dst : Expr := (.param "dst" u)
  ⟨"hash_vector", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "width" w8), (.mk "out" "uint8_t[32]" none (some "32") false)]),
        (.declare [(.mk "parts" "RsSpan[64]" none (some "64") false)]),
        (.declare [(.named "count" sz)]),
        (.branch (.load (.arrow "deques" "Deques *" (.load m)))
          (.block [
            .declare [.named "selectors" w8],
            .branch (.op "||" i
              (.unary "!" i (.call b
                (.convert .function "_Bool (*)(Reader *, uint8_t *, uint8_t *)"
                  (.fn "rs_hash_fields" "_Bool (Reader *, uint8_t *, uint8_t *)"))
                [.load r, .unary "&" "uint8_t *" width, .unary "&" "uint8_t *" (.var "selectors" w8)]))
              (.unary "!" i (.call b
                (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *, size_t *, unsigned int)"
                  (.fn "rs_segment_list" "_Bool (Machine *, Reader *, RsSpan *, size_t *, unsigned int)"))
                [.load m, .load r, .convert .array "RsSpan *" parts, .unary "&" "size_t *" count,
                 .convert .integral u (.load (.var "selectors" w8))])))
              (.ret (.convert .truth b .no)) .absent])
          (.branch
            (.op "||" i
              (.op "||" i
                (.op "||" i
                  (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" width)]))
                  (.op "==" i (.convert .integral i (.load width)) (.num 0 i)))
                (.op ">" i (.convert .integral i (.load width)) (.num maxWidth i)))
              (.unary "!" i
                (.call b callRsSegments
                  [
                    (.load m),
                    (.load r),
                    (.convert .array "RsSpan *" parts),
                    (.unary "&" "size_t *" count)])))
            (.ret (.convert .truth b .no))
            .absent)),
        (.declare
          [
            (.initialized "length" sz
              (.call sz callTotalLength
                [(.convert .noop "const RsSpan *" (.convert .array "RsSpan *" parts)), (.load count)]))]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op ">" i (.load length) (.convert .integral sz (.num maxBytes i)))
              (.unary "!" i
                (.call b callDebit
                  [(.load m), (.call sz callVectorWork [(.load length), (.load count)])])))
            (.unary "!" i
              (.call b callDigest
                [
                  (.load m),
                  (.convert .integral "RsHash" (.enumVal "RS_SHA256")),
                  (.convert .noop "const RsSpan *" (.convert .array "RsSpan *" parts)),
                  (.load count),
                  (.convert .array "uint8_t *" vOut)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval (.unary "++" w32 (.dot "hash_calls" w32 (.arrow "result" "RsResult" (.load m))))),
        (.eval
          (.update "+=" w32 w32
            (.dot "hash_blocks" w32 (.arrow "result" "RsResult" (.load m)))
            (.cast .integral w32 (.call sz callBlocks [(.load length)])))),
        (.ret
          (.call b callRsWriteValue
            [
              (.load m),
              (.load dst),
              (.load
                (.literal "RsSpan"
                  (.init "RsSpan"
                    [
                      (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" vOut)),
                      (.convert .integral sz (.load width))])))]))])⟩

def hashVector : Program := hashVectorHandler 32 1024

def readIntegerHandler (limit : Nat) (seed : UInt64) (shift : Fin 64) : Program :=
  let data : Expr := (.param "data" "RsSpan")
  let value : Expr := (.param "value" "uint64_t *")
  let vI : Expr := (.var "i" sz)
  ⟨"read_integer", b, "static ", [(.named "data" "RsSpan"), (.named "value" "uint64_t *")],
    (.block
      [
        (.branch
          (.op ">" i (.load (.dot "len" sz data)) (.convert .integral sz (.num limit i)))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval (.op "=" w64 (.unary "*" w64 (.load value)) (.convert .integral w64 (.num seed.toNat i)))),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load (.dot "len" sz data)))
          (.unary "++" sz vI)
          (.eval
            (.op "=" w64
              (.unary "*" w64 (.load value))
              (.op "|" w64
                (.group (.op "<<" w64 (.load (.unary "*" w64 (.load value))) (.num shift.val i)))
                (.convert .integral w64
                  (.convert .unqual w8
                    (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" data)) (.load vI)))))))),
        (.ret (.convert .truth b .yes))])⟩

def readInteger : Program := readIntegerHandler (limit := 8) (seed := 0) (shift := 8)

def putBeHandler (shift : Fin 64) : Program :=
  let width : Expr := (.param "width" sz)
  let bytes : Expr := (.param "bytes" "uint8_t *")
  let value : Expr := (.param "value" w64)
  ⟨"put_be", "void", "static ", [(.mk "bytes" "uint8_t *" none (some "8") false), (.named "width" sz), (.named "value" w64)],
    (.block
      [
        (.whileLoop
          (.load width)
          (.block
            [
              (.eval
                (.op "=" w8
                  (.index w8 (.load bytes) (.unary "--" sz width))
                  (.cast .integral w8 (.load value)))),
              (.eval (.update ">>=" w64 w64 value (.num shift.val i)))]))])⟩

def putBe : Program := putBeHandler 8

def digestChainHandler (initial : UInt8) (firstState fromEnd appended nextState : Nat) : Program :=
  let parts : Expr := (.param "parts" "RsSpan *")
  let count : Expr := (.param "count" sz)
  let counter : Expr := (.var "counter" "uint8_t[8]")
  let width : Expr := (.param "width" u)
  let state : Expr := (.param "state" "RsSpan")
  let start : Expr := (.param "start" u)
  let j : Expr := (.var "j" u)
  let vEnd : Expr := (.param "end" u)
  let m : Expr := (.param "m" "Machine *")
  let next : Expr := (.var "next" "uint8_t[32]")
  let vOut : Expr := (.param "out" "uint8_t *")
  ⟨"digest_chain", b, "static ", [
      (.named "m" "Machine *"),
      (.mk "parts" "RsSpan *" none (some "64") false),
      (.named "count" sz),
      (.named "state" "RsSpan"),
      (.named "start" u),
      (.named "end" u),
      (.named "width" u),
      (.mk "out" "uint8_t *" none (some "32") false)],
    (.block
      [
        (.declare
          [
            (.mk "counter" "uint8_t[8]"
              (some
                (.init "uint8_t[8]" [(.filling [(.zero w8), (.convert .integral w8 (.num initial.toNat i))])]))
              (some "8")
              false),
            (.mk "next" "uint8_t[32]" none (some "32") false)]),
        (.eval
          (.op "=" "RsSpan"
            (.index "RsSpan" (.load parts) (.load count))
            (.load
              (.literal "RsSpan"
                (.init "RsSpan"
                  [
                    (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" counter)),
                    (.convert .integral sz (.load width))]))))),
        (.eval
          (.op "=" "RsSpan"
            (.index "RsSpan"
              (.load parts)
              (.op "+" sz (.load count) (.convert .integral sz (.num firstState i))))
            (.load state))),
        (.forLoop
          (.declare [(.initialized "j" u (.load start))])
          (.op "<" i (.load j) (.load vEnd))
          (.unary "++" u j)
          (.block
            [
              (.eval
                (.op "=" w8
                  (.index w8
                    (.convert .array "uint8_t *" counter)
                    (.op "-" u (.load width) (.convert .integral u (.num fromEnd i))))
                  (.cast .integral w8 (.load j)))),
              (.comment "end is an immediate byte"),
              (.branch
                (.unary "!" i
                  (.call b callDigest
                    [
                      (.load m),
                      (.convert .integral "RsHash" (.enumVal "RS_SHA256")),
                      (.convert .noop "const RsSpan *" (.load parts)),
                      (.op "+" sz (.load count) (.convert .integral sz (.num appended i))),
                      (.convert .array "uint8_t *" next)]))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.call "void *" callMemcpy
                  [
                    (.convert .bit "void *" (.load vOut)),
                    (.convert .bit "const void *" (.convert .array "uint8_t *" next)),
                    (.load (.dot "len" sz state))])),
              (.eval
                (.op "=" "RsSpan"
                  (.index "RsSpan"
                    (.load parts)
                    (.op "+" sz (.load count) (.convert .integral sz (.num nextState i))))
                  (.load
                    (.literal "RsSpan"
                      (.init "RsSpan"
                        [
                          (.convert .noop "const uint8_t *" (.load vOut)),
                          (.load (.dot "len" sz state))])))))])),
        (.ret (.convert .truth b .yes))])⟩

def digestChain : Program := digestChainHandler
  (initial := 0) (firstState := 1) (fromEnd := 1) (appended := 2) (nextState := 1)

def chainHandler (spec : ChainSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let state : Expr := (.var "state" "RsSpan")
  let startBytes : Expr := (.var "start_bytes" "RsSpan")
  let vEnd : Expr := (.var "end" w8)
  let widths : Expr := (.var "widths" w8)
  let start : Expr := (.var "start" w64)
  let parts : Expr := (.var "parts" "RsSpan[64]")
  let count : Expr := (.var "count" sz)
  let vPrefix : Expr := (.var "prefix" sz)
  let width : Expr := (.var "width" u)
  let size : Expr := (.var "size" u)
  let rounds : Expr := (.var "rounds" u)
  let work : Expr := (.var "work" sz)
  let dst : Expr := (.param "dst" u)
  let vOut : Expr := (.var "out" "uint8_t[32]")
  let ok : Expr := (.var "ok" b)
  let word : ChainSpec.Word → Expr
    | .start => .cast .integral u (.load start)
    | .stop => .convert .integral u (.load vEnd)
    | .width => .load width
  ⟨"chain", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare
          [
            (.named "state" "RsSpan"),
            (.named "start_bytes" "RsSpan"),
            (.mk "parts" "RsSpan[64]" none (some "64") false)]),
        (.declare
          [(.named "end" w8), (.named "widths" w8), (.mk "out" "uint8_t[32]" none (some "32") false)]),
        (.declare [(.named "start" w64)]),
        (.declare [(.named "count" sz)]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op "||" i
                (.op "||" i
                  (.op "||" i
                    (.unary "!" i
                      (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" state)]))
                    (.unary "!" i
                      (.call b callRsOperand
                        [(.load m), (.load r), (.unary "&" "RsSpan *" startBytes)])))
                  (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" vEnd)])))
                (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" widths)])))
              (.unary "!" i
                (.call b callReadInteger [(.load startBytes), (.unary "&" "uint64_t *" start)])))
            (.unary "!" i
              (.call b callRsSegments
                [
                  (.load m),
                  (.load r),
                  (.convert .array "RsSpan *" parts),
                  (.unary "&" "size_t *" count)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "width" u
              (.convert .integral u
                (.op "+" i
                  (.num 1 i)
                  (.group (.op ">>" i (.convert .integral i (.load widths)) (.num spec.shift i)))))),
            (.initialized "size" u
              (.convert .integral u
                (.op "+" i
                  (.num 1 i)
                  (.group (.op "&" i (.convert .integral i (.load widths)) (.num spec.mask i))))))]),
        (.declare
          [
            (.initialized "prefix" sz
              (.call sz callTotalLength
                [(.convert .noop "const RsSpan *" (.convert .array "RsSpan *" parts)), (.load count)]))]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op "||" i
                (.op ">" i (.load count) (.convert .integral sz (.num spec.parts i)))
                (.op ">" i
                  (.op "+" sz
                    (.op "+" sz (.load vPrefix) (.convert .integral sz (.load width)))
                    (.convert .integral sz (.load size)))
                  (.convert .integral sz (.num spec.capacity i))))
              (.op "!=" i (.load (.dot "len" sz state)) (.convert .integral sz (.load size))))
            (.op ">" i (.load start) (.convert .integral w64 (.load vEnd))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "rounds" u
              (.op "-" u (word spec.subtract.1) (word spec.subtract.2)))]),
        (.declare
          [
            (.initialized "work" sz
              (.cond sz
                (.load (.arrow "deques" "Deques *" (.load m)))
                (.call sz callDeclaredChainWork
                  [(.load vPrefix), (.load count), (.load width), (.load size), (.load rounds)])
                (.call sz callChainWork
                  [(.load vPrefix), (.load count), (.load width), (.load size), (.load rounds)])))]),
        (.branch
          (.unary "!" i (.call b callDebit [(.load m), (.load work)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.unary "!" i (.load rounds))
          (.ret (.call b callRsWriteValue [(.load m), (.load dst), (.load state)]))
          .absent),
        (.declare
          [
            (.initialized "ok" b
              (.convert .truth b
                (.cond i
                  (.convert .unqual "_Bool (*)(void *, const RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"
                    (.arrow "chain" "_Bool (*const)(void *, const RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"
                      (.load (.arrow "v" "const RsVerifier *" (.load m)))))
                  (.convert .integral i
                    (.call b
                      (.convert .unqual "_Bool (*)(void *, const RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"
                        (.arrow "chain" "_Bool (*const)(void *, const RsSpan *, size_t, RsSpan, unsigned int, unsigned int, unsigned int, uint8_t *)"
                          (.load (.arrow "v" "const RsVerifier *" (.load m)))))
                      [
                        (.convert .unqual "void *"
                          (.arrow "user" "void *const"
                            (.load (.arrow "v" "const RsVerifier *" (.load m))))),
                        (.convert .noop "const RsSpan *" (.convert .array "RsSpan *" parts)),
                        (.load count),
                        (.load state),
                        (word spec.accelerated.1),
                        (word spec.accelerated.2.1),
                        (word spec.accelerated.2.2),
                        (.convert .array "uint8_t *" vOut)]))
                  (.convert .integral i
                    (.call b callDigestChain
                      [
                        (.load m),
                        (.convert .array "RsSpan *" parts),
                        (.load count),
                        (.load state),
                        (word spec.portable.1),
                        (word spec.portable.2.1),
                        (word spec.portable.2.2),
                        (.convert .array "uint8_t *" vOut)])))))]),
        (.branch (.unary "!" i (.load ok)) (.ret (.convert .truth b .no)) .absent),
        (.eval
          (.update "+=" w32 u
            (.dot "hash_calls" w32 (.arrow "result" "RsResult" (.load m)))
            (.load rounds))),
        (.eval
          (.update "+=" w32 w32
            (.dot "hash_blocks" w32 (.arrow "result" "RsResult" (.load m)))
            (.cast .integral w32
              (.group
                (.op "*" sz
                  (.convert .integral sz (.load rounds))
                  (.call sz callBlocks
                    [
                      (.op "+" sz
                        (.op "+" sz (.load vPrefix) (.convert .integral sz (.load width)))
                        (.convert .integral sz (.load size)))])))))),
        (.ret
          (.call b callRsWriteValue
            [
              (.load m),
              (.load dst),
              (.load
                (.literal "RsSpan"
                  (.init "RsSpan"
                    [
                      (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" vOut)),
                      (.convert .integral sz (.load size))])))]))])⟩

def chain : Program := chainHandler {
  shift := 5, mask := 31, parts := 62, capacity := 1024
  subtract := (.stop,.start)
  accelerated := (.start,.stop,.width)
  portable := (.start,.stop,.width) }

def pathHandler (spec : PathSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let vPrefix : Expr := (.var "prefix" "RsSpan")
  let indexBytes : Expr := (.var "index_bytes" "RsSpan")
  let index : Expr := (.var "index" w64)
  let mode : Expr := (.var "mode" w8)
  let widths : Expr := (.var "widths" w8)
  let selector : Expr := (.var "selector" w8)
  let width : Expr := (.var "width" u)
  let size : Expr := (.var "size" u)
  let node : Expr := (.var "node" "RsSpan")
  let depth : Expr := (.var "depth" u)
  let siblings : Expr := (.var "siblings" "RsSpan")
  let preimage : Expr := (.var "preimage" sz)
  let leaf : Expr := (.var "leaf" u)
  let logicalBlocks : Expr := (.var "logical_blocks" sz)
  let work : Expr := (.var "work" sz)
  let heightBytes : Expr := (.var "height_bytes" "uint8_t[8]")
  let address : Expr := (.var "address" "uint8_t[8]")
  let parts : Expr := (.var "parts" "RsSpan[5]")
  let vOut : Expr := (.var "out" "uint8_t[32]")
  let current : Expr := (.var "current" "uint8_t[32]")
  let h : Expr := (.var "h" u)
  let right : Expr := (.var "right" b)
  let sibling : Expr := (.var "sibling" "RsSpan")
  let dst : Expr := (.param "dst" u)
  let child (siblingFirst : Bool) : Expr :=
    if siblingFirst then .cond "RsSpan" (.convert .integral i (.load right)) (.load sibling) (.load node)
    else .cond "RsSpan" (.convert .integral i (.load right)) (.load node) (.load sibling)
  ⟨"path", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare
          [
            (.named "prefix" "RsSpan"),
            (.named "index_bytes" "RsSpan"),
            (.named "node" "RsSpan"),
            (.named "siblings" "RsSpan")]),
        (.declare [(.named "mode" w8), (.named "widths" w8), (.named "selector" w8)]),
        (.declare [(.named "index" w64)]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op "||" i
                (.op "||" i
                  (.op "||" i
                    (.unary "!" i
                      (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" vPrefix)]))
                    (.unary "!" i
                      (.call b callRsOperand
                        [(.load m), (.load r), (.unary "&" "RsSpan *" indexBytes)])))
                  (.unary "!" i
                    (.call b callReadInteger [(.load indexBytes), (.unary "&" "uint64_t *" index)])))
                (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" mode)])))
              (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" widths)])))
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" selector)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "width" u
              (.convert .integral u
                (.op "+" i
                  (.num 1 i)
                  (.group (.op ">>" i (.convert .integral i (.load widths)) (.num spec.input.shift i)))))),
            (.initialized "size" u
              (.convert .integral u
                (.op "+" i
                  (.num 1 i)
                  (.group (.op "&" i (.convert .integral i (.load widths)) (.num spec.input.mask i))))))]),
        (.declare
          [
            (.initialized "depth" u
              (.convert .integral u (.op "&" i (.convert .integral i (.load mode)) (.num spec.input.levels i)))),
            (.initialized "leaf" u
              (.convert .integral u (.op ">>" i (.convert .integral i (.load mode)) (.num spec.input.leafShift i))))]),
        (.branch
          (.op ">" i
            (.load index)
            (.group
              (.op ">>" "unsigned long long"
                (.maxVal 64)
                (.group
                  (.op "*" u
                    (.convert .integral u (.num spec.input.index.1 i))
                    (.group (.op "-" u (.convert .integral u (.num spec.input.index.2 i)) (.load width))))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "==" i (.convert .integral i (.load selector)) (.hex spec.input.marker.toNat i))
          (.block
            [
              (.branch
                (.unary "!" i
                  (.call b callRsTake
                    [
                      (.unary "&" "Reader *" (.arrow "stream" "Reader" (.load m))),
                      (.convert .integral sz (.load size)),
                      (.unary "&" "RsSpan *" node)]))
                (.ret (.convert .truth b .no))
                .absent)])
          (.branch
            (.unary "!" i
              (.call b callRsSource [(.load m), (.load selector), (.unary "&" "RsSpan *" node)]))
            (.block [(.ret (.convert .truth b .no))])
            .absent)),
        (.branch
          (.op "||" i
            (.op "!=" i (.load (.dot "len" sz node)) (.convert .integral sz (.load size)))
            (.unary "!" i
              (.call b callRsTake
                [
                  (.unary "&" "Reader *" (.arrow "stream" "Reader" (.load m))),
                  (.convert .integral sz (.op "*" u (.load depth) (.load size))),
                  (.unary "&" "RsSpan *" siblings)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "preimage" sz
              (.op "+" sz
                (.op "+" sz
                  (.load (.dot "len" sz vPrefix))
                  (.convert .integral sz (.op "*" u (.convert .integral u (.num spec.input.factors.1 i)) (.load width))))
                (.convert .integral sz (.op "*" u (.convert .integral u (.num spec.input.factors.2 i)) (.load size)))))]),
        (.declare
          [
            (.initialized "logical_blocks" sz
              (.call sz callPathBlocks [(.load preimage), (.load size), (.load depth), (.load leaf)]))]),
        (.declare
          [
            (.initialized "work" sz
              (.cond sz
                (.load (.arrow "deques" "Deques *" (.load m)))
                (.call sz callDeclaredPathWork [(.load preimage), (.load depth), (.load leaf)])
                (.call sz callPathWork [(.load logicalBlocks), (.load depth), (.load leaf)])))]),
        (.branch
          (.op "||" i
            (.op ">" i (.load preimage) (.convert .integral sz (.num spec.input.capacity i)))
            (.unary "!" i (.call b callDebit [(.load m), (.load work)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.mk "height_bytes" "uint8_t[8]"
              (some
                (.init "uint8_t[8]" [(.filling [(.zero w8), (.convert .integral w8 (.num spec.initial.toNat i))])]))
              (some "8")
              false),
            (.mk "address" "uint8_t[8]" none (some "8") false),
            (.mk "out" "uint8_t[32]" none (some "32") false),
            (.mk "current" "uint8_t[32]" none (some "32") false)]),
        (.declare
          [
            (.mk "parts" "RsSpan[5]"
              (some
                (.init "RsSpan[5]"
                  [
                    (.load vPrefix),
                    (.init "RsSpan"
                      [
                        (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" heightBytes)),
                        (.convert .integral sz (.load width))]),
                    (.init "RsSpan"
                      [
                        (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" address)),
                        (.convert .integral sz (.load width))]),
                    (.load node),
                    (.init "RsSpan"
                      [
                        (.convert .nullPtr "const uint8_t *" .null),
                        (.convert .integral sz (.num 0 i))])]))
              (some "5")
              false)]),
        (.branch
          (.load leaf)
          (.block
            [
              (.eval
                (.call "void" callPutBe
                  [
                    (.convert .array "uint8_t *" address),
                    (.convert .integral sz (.load width)),
                    (.load index)])),
              (.branch
                (.unary "!" i
                  (.call b callDigest
                    [
                      (.load m),
                      (.convert .integral "RsHash" (.enumVal "RS_SHA256")),
                      (.convert .noop "const RsSpan *" (.convert .array "RsSpan *" parts)),
                      (.convert .integral sz (.num spec.leafCount i)),
                      (.convert .array "uint8_t *" vOut)]))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.call "void *" callMemcpy
                  [
                    (.convert .bit "void *" (.convert .array "uint8_t *" current)),
                    (.convert .bit "const void *" (.convert .array "uint8_t *" vOut)),
                    (.convert .integral "unsigned long" (.load size))])),
              (.eval
                (.op "=" "RsSpan" node
                  (.load
                    (.literal "RsSpan"
                      (.init "RsSpan"
                        [
                          (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" current)),
                          (.convert .integral sz (.load size))])))))])
          .absent),
        (.forLoop
          (.declare [(.initialized "h" u (.convert .integral u (.num spec.loop.start i)))])
          (.op "<=" i (.load h) (.load depth))
          (.unary "++" u h)
          (.block
            [
              (.declare
                [
                  (.initialized "sibling" "RsSpan"
                    (.init "RsSpan"
                      [
                        (.op "+" "const uint8_t *"
                          (.load (.dot "data" "const uint8_t *" siblings))
                          (.op "*" u
                            (.group (.op "-" u (.load h) (.convert .integral u (.num spec.loop.offset i))))
                            (.load size))),
                        (.convert .integral sz (.load size))]))]),
              (.declare
                [
                  (.initialized "right" b
                    (.convert .truth b
                      (.op "!=" i
                        (.group (.op "&" w64 (.load index) (.convert .integral w64 (.num 1 u))))
                        (.convert .integral w64 (.num 0 i)))))]),
              (.eval
                (.op "=" "RsSpan"
                  (.index "RsSpan" (.convert .array "RsSpan *" parts) (.num 3 i))
                  (child spec.loop.siblingLeft))),
              (.eval
                (.op "=" "RsSpan"
                  (.index "RsSpan" (.convert .array "RsSpan *" parts) (.num 4 i))
                  (child spec.loop.siblingRight))),
              (.eval (.update ">>=" w64 w64 index (.num spec.loop.shift i))),
              (.eval
                (.op "=" w8
                  (.index w8
                    (.convert .array "uint8_t *" heightBytes)
                    (.op "-" u (.load width) (.convert .integral u (.num spec.loop.fromEnd i))))
                  (.cast .integral w8 (.load h)))),
              (.eval
                (.call "void" callPutBe
                  [
                    (.convert .array "uint8_t *" address),
                    (.convert .integral sz (.load width)),
                    (.load index)])),
              (.branch
                (.unary "!" i
                  (.call b callDigest
                    [
                      (.load m),
                      (.convert .integral "RsHash" (.enumVal "RS_SHA256")),
                      (.convert .noop "const RsSpan *" (.convert .array "RsSpan *" parts)),
                      (.convert .integral sz (.num spec.loop.count i)),
                      (.convert .array "uint8_t *" vOut)]))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.call "void *" callMemcpy
                  [
                    (.convert .bit "void *" (.convert .array "uint8_t *" current)),
                    (.convert .bit "const void *" (.convert .array "uint8_t *" vOut)),
                    (.convert .integral "unsigned long" (.load size))])),
              (.eval
                (.op "=" "RsSpan" node
                  (.load
                    (.literal "RsSpan"
                      (.init "RsSpan"
                        [
                          (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" current)),
                          (.convert .integral sz (.load size))])))))])),
        (.eval
          (.update "+=" w32 u
            (.dot "hash_calls" w32 (.arrow "result" "RsResult" (.load m)))
            (.op "+" u (.load depth) (.load leaf)))),
        (.eval
          (.update "+=" w32 w32
            (.dot "hash_blocks" w32 (.arrow "result" "RsResult" (.load m)))
            (.cast .integral w32 (.load logicalBlocks)))),
        (.ret (.call b callRsWriteValue [(.load m), (.load dst), (.load node)]))])⟩

def path : Program := pathHandler {
  input := { shift := 5, mask := 31, levels := 127, leafShift := 7,
             index := (8,8), marker := 255, factors := (2,2), capacity := 1024 }
  initial := 0, leafCount := 4
  loop := { start := 1, offset := 1, siblingLeft := true, siblingRight := false,
            shift := 1, fromEnd := 1, count := 5 } }

def rsHashOp : Program :=
  let op : Expr := (.param "op" u)
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let dst : Expr := (.param "dst" u)
  ⟨"rs_hash_op", b, "", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "op" u), (.named "dst" u)],
    (.block
      [
        (.switch
          (.load op)
          (.block
            [
              (.label
                (.enumVal "OP_HASH")
                (.ret (.call b callHashVector [(.load m), (.load r), (.load dst)]))),
              (.label
                (.enumVal "OP_PATH")
                (.ret (.call b callPath [(.load m), (.load r), (.load dst)]))),
              (.label
                (.enumVal "OP_CHAIN")
                (.ret (.call b callChain [(.load m), (.load r), (.load dst)]))),
              (.fallback (.ret (.convert .truth b .no)))]))])⟩

private def algorithm : HashAlgorithm → Expr
  | .sha256 => .convert .integral "RsHash" (.enumVal "RS_SHA256")
  | .sha1 => .convert .integral "RsHash" (.enumVal "RS_SHA1")
  | .ripemd160 => .convert .integral "RsHash" (.enumVal "RS_RIPEMD160")

private def policyLabel : PolicyHashSpec.Label → Expr
  | .ripemd160 => .enumVal "P_RIPEMD160"
  | .sha1 => .enumVal "P_SHA1"
  | .hash256 => .enumVal "P_HASH256"
  | .hash160 => .enumVal "P_HASH160"

def policyHandler (spec : PolicyHashSpec) : Program :=
  let kind : Expr := (.param "kind" u)
  let first : Expr := (.var "first" "RsHash")
  let last : Expr := (.var "last" "RsHash")
  let value : Expr := (.param "value" "RsSpan")
  let calls : Expr := (.var "calls" u)
  let logicalBlocks : Expr := (.var "logical_blocks" sz)
  let m : Expr := (.param "m" "Machine *")
  let ripemdBlocks : Expr := (.var "ripemd_blocks" sz)
  let inner : Expr := (.var "inner" "uint8_t[32]")
  let vOut : Expr := (.var "out" "uint8_t[32]")
  let dst : Expr := (.param "dst" u)
  let arm (a : PolicyHashSpec.Arm) : List Stmt :=
    let set := Expr.op "=" "RsHash" last (algorithm a.algorithm)
    let assign := if a.both then Expr.op "=" "RsHash" first set else set
    [.label (policyLabel a.label) (.eval assign), .stop]
  ⟨"rs_policy_hash", b, "", [(.named "m" "Machine *"), (.named "kind" u), (.named "value" "RsSpan"), (.named "dst" u)],
    (.block
      [
        (.declare
          [
            (.initialized "first" "RsHash" (algorithm spec.initial)),
            (.named "last" "RsHash")]),
        (.switch (.load kind)
          (.block (spec.arms.flatMap arm ++ [.fallback (.ret (.convert .truth b .no))]))),
        (.declare
          [
            (.initialized "calls" u
              (.convert .integral u
                (.cond i
                  (.op "==" i
                    (.convert .integral u (.load first))
                    (.convert .integral u (.enumVal "RS_SHA256")))
                  (.num spec.calls.1 i)
                  (.num spec.calls.2 i))))]),
        (.declare
          [
            (.initialized "logical_blocks" sz
              (.op "-" sz
                (.op "+" sz
                  (.call sz callBlocks [(.load (.dot "len" sz value))])
                  (.convert .integral sz (.load calls)))
                (.convert .integral sz (.num spec.subtract i))))]),
        (.declare
          [
            (.mk "out" "uint8_t[32]" none (some "32") false),
            (.mk "inner" "uint8_t[32]" none (some "32") false)]),
        (.declare
          [
            (.initialized "ripemd_blocks" sz
              (.cond sz
                (.op "==" i
                  (.convert .integral u (.load first))
                  (.convert .integral u (.enumVal "RS_RIPEMD160")))
                (.load logicalBlocks)
                (.convert .integral sz
                  (.op "==" i
                    (.convert .integral u (.load last))
                    (.convert .integral u (.enumVal "RS_RIPEMD160"))))))]),
        (.branch
          (.unary "!" i
            (.call b callDebit
              [
                (.load m),
                (.op "+" sz
                  (.op "+" sz (.convert .integral sz (.load calls)) (.load logicalBlocks))
                  (.call sz callUnits [(.load ripemdBlocks), (.convert .integral sz (.num spec.divisor i))]))]))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "==" i (.load calls) (.convert .integral u (.num spec.inner.1 i)))
          (.block
            [
              (.branch
                (.unary "!" i
                  (.call b callDigest
                    [
                      (.load m),
                      (.load first),
                      (.convert .noop "const RsSpan *" (.unary "&" "RsSpan *" value)),
                      (.convert .integral sz (.num 1 i)),
                      (.convert .array "uint8_t *" inner)]))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.op "=" "RsSpan" value
                  (.load
                    (.literal "RsSpan"
                      (.init "RsSpan"
                        [
                          (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" inner)),
                          (.convert .integral sz (.num spec.inner.2 i))])))))])
          .absent),
        (.branch
          (.unary "!" i
            (.call b callDigest
              [
                (.load m),
                (.load last),
                (.convert .noop "const RsSpan *" (.unary "&" "RsSpan *" value)),
                (.convert .integral sz (.num 1 i)),
                (.convert .array "uint8_t *" vOut)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.update "+=" w32 u
            (.dot "hash_calls" w32 (.arrow "result" "RsResult" (.load m)))
            (.load calls))),
        (.eval
          (.update "+=" w32 w32
            (.dot "hash_blocks" w32 (.arrow "result" "RsResult" (.load m)))
            (.cast .integral w32 (.load logicalBlocks)))),
        (.ret
          (.call b callRsWriteValue
            [
              (.load m),
              (.load dst),
              (.load
                (.literal "RsSpan"
                  (.init "RsSpan"
                    [
                      (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" vOut)),
                      (.convert .integral sz
                        (.cond u
                          (.op "==" i
                            (.convert .integral u (.load last))
                            (.convert .integral u (.enumVal "RS_SHA256")))
                          (.num spec.output.1 u)
                          (.num spec.output.2 u)))])))]))])⟩

def rsPolicyHash : Program := policyHandler {
  initial := .sha256
  arms := [⟨.ripemd160,true,.ripemd160⟩,⟨.sha1,true,.sha1⟩,
           ⟨.hash256,false,.sha256⟩,⟨.hash160,false,.ripemd160⟩]
  calls := (2,1), subtract := 1, divisor := 4
  inner := (2,32), output := (32,20) }

def programs := [
  totalLength,
  digest,
  hashVector,
  readInteger,
  putBe,
  digestChain,
  chain,
  path,
  rsHashOp,
  rsPolicyHash]

end RegScript.RestrictedC.Verifier.Hash
