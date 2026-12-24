import RegScript.Verifier.Programs.PolicySpec
import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Policy

private def callArithmetic : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "arithmetic" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
private def callByteop : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "byteop" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
private def callDebit : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
private def callEncodeScriptNumber : Expr :=
  (.convert .function "size_t (*)(uint8_t *, uint64_t)"
    (.fn "encode_script_number" "size_t (uint8_t *, uint64_t)"))
private def callEncodeUnsigned : Expr :=
  (.convert .function "void (*)(uint8_t *, uint64_t, size_t, _Bool)"
    (.fn "encode_unsigned" "void (uint8_t *, uint64_t, size_t, _Bool)"))
private def callLoadCurve : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *)"
    (.fn "load_curve" "_Bool (Machine *, Reader *)"))
private def callMemcmp : Expr :=
  (.convert .function "int (*)(const void *, const void *, unsigned long)"
    (.fn "memcmp" "int (const void *, const void *, unsigned long)"))
private def callNumericOperand : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, uint64_t *)"
    (.fn "numeric_operand" "_Bool (Machine *, Reader *, uint64_t *)"))
private def callProductHigh : Expr :=
  (.convert .function "uint64_t (*)(uint64_t, uint64_t)"
    (.fn "product_high" "uint64_t (uint64_t, uint64_t)"))
private def callPutBool : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, _Bool)"
    (.fn "put_bool" "_Bool (Machine *, unsigned int, _Bool)"))
private def callReadUnsigned : Expr :=
  (.convert .function "uint64_t (*)(RsSpan, _Bool)" (.fn "read_unsigned" "uint64_t (RsSpan, _Bool)"))
private def callRsAltPop : Expr :=
  (.convert .function "_Bool (*)(Machine *, RsSpan *)"
    (.fn "rs_alt_pop" "_Bool (Machine *, RsSpan *)"))
private def callRsAltPush : Expr :=
  (.convert .function "_Bool (*)(Machine *, RsSpan)" (.fn "rs_alt_push" "_Bool (Machine *, RsSpan)"))
private def callRsByte : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
private def callRsCompact : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint64_t *)"
    (.fn "rs_compact" "_Bool (Reader *, uint64_t *)"))
private def callRsOperand : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *)"
    (.fn "rs_operand" "_Bool (Machine *, Reader *, RsSpan *)"))
private def callRsPolicyHash : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan, unsigned int)"
    (.fn "rs_policy_hash" "_Bool (Machine *, unsigned int, RsSpan, unsigned int)"))
private def callRsSource : Expr :=
  (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
    (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)"))
private def callRsStackAt : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t, _Bool, RsSpan *)"
    (.fn "rs_stack_at" "_Bool (Machine *, size_t, _Bool, RsSpan *)"))
private def callRsTake : Expr :=
  (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
    (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
private def callRsWriteValue : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
    (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
private def callSchnorr : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "schnorr" "_Bool (Machine *, Reader *, unsigned int)"))
private def callScriptNumber : Expr :=
  (.convert .function "_Bool (*)(RsSpan, uint64_t *)"
    (.fn "script_number" "_Bool (RsSpan, uint64_t *)"))
private def callTimelock : Expr :=
  (.convert .function "_Bool (*)(const RsVerifier *, unsigned int, RsSpan)"
    (.fn "timelock" "_Bool (const RsVerifier *, unsigned int, RsSpan)"))
private def callTruth : Expr :=
  (.convert .function "_Bool (*)(RsSpan, _Bool)" (.fn "truth" "_Bool (RsSpan, _Bool)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))
private def callWordBoundary : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "word_boundary" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
private def callWriteWord : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, uint64_t)"
    (.fn "write_word" "_Bool (Machine *, unsigned int, uint64_t)"))

def scriptNumberHandler (spec : ScriptNumberSpec) : Program :=
  let v : Expr := (.param "v" "RsSpan")
  let vI : Expr := (.var "i" sz)
  let magnitude : Expr := (.var "magnitude" w64)
  let mask : Expr := (.var "mask" u)
  let negative : Expr := (.var "negative" b)
  let vOut : Expr := (.param "out" "uint64_t *")
  ⟨"script_number", b, "static ", [(.named "v" "RsSpan"), (.named "out" "uint64_t *")],
    (.block
      [
        (.branch
          (.op "||" i
            (.op ">" i (.load (.dot "len" sz v)) (.convert .integral sz (.num spec.maxWidth i)))
            (.group
              (.op "&&" i
                (.op "==" i (.load (.dot "len" sz v)) (.convert .integral sz (.num spec.maxWidth i)))
                (.group
                  (.op "&" i
                    (.convert .integral i
                      (.convert .unqual w8
                        (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" v)) (.num spec.magnitudeBytes i))))
                    (.hex (spec.sign - 1) i))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "negative" b
              (.convert .truth b
                (.op "&&" i
                  (.load (.dot "len" sz v))
                  (.group
                    (.op "&" i
                      (.convert .integral i
                        (.convert .unqual w8
                          (.index "const uint8_t"
                            (.load (.dot "data" "const uint8_t *" v))
                            (.op "-" sz (.load (.dot "len" sz v)) (.convert .integral sz (.num 1 i))))))
                      (.hex spec.sign i))))))]),
        (.declare [(.initialized "magnitude" w64 (.convert .integral w64 (.num 0 i)))]),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "&&" i
            (.op "<" i (.load vI) (.load (.dot "len" sz v)))
            (.op "<" i (.load vI) (.convert .integral sz (.num spec.magnitudeBytes i))))
          (.unary "++" sz vI)
          (.block
            [
              (.declare
                [
                  (.initialized "mask" u
                    (.convert .integral u
                      (.cond i
                        (.op "==" i
                          (.op "+" sz (.load vI) (.convert .integral sz (.num 1 i)))
                          (.load (.dot "len" sz v)))
                        (.hex (spec.sign - 1) i)
                        (.hex 0xff i))))]),
              (.eval
                (.update "|=" w64 w64 magnitude
                  (.op "<<" w64
                    (.cast .integral w64
                      (.group
                        (.op "&" u
                          (.convert .integral u
                            (.convert .unqual w8
                              (.index "const uint8_t"
                                (.load (.dot "data" "const uint8_t *" v))
                                (.load vI))))
                          (.load mask))))
                    (.group (.op "*" sz (.convert .integral sz (.num spec.shift i)) (.load vI))))))])),
        (.branch
          (.op "||" i
            (.op ">" i (.load magnitude) .signBit)
            (.group
              (.op "&&" i (.op "==" i (.load magnitude) .signBit) (.unary "!" i (.load negative)))))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.op "=" w64
            (.unary "*" w64 (.load vOut))
            (.cond w64
              (.convert .integral i (.load negative))
              (.op "-" w64 (.convert .integral w64 (.num 0 i)) (.load magnitude))
              (.load magnitude)))),
        (.ret (.convert .truth b .yes))])⟩

def scriptNumber : Program := scriptNumberHandler {
  maxWidth := 9, magnitudeBytes := 8, sign := 0x80, shift := 8 }

def encodeScriptNumberHandler (spec : ScriptEncodeSpec) : Program :=
  let bits : Expr := (.param "bits" w64)
  let negative : Expr := (.var "negative" b)
  let magnitude : Expr := (.var "magnitude" w64)
  let encoded : Expr := (.param "encoded" "uint8_t *")
  let n : Expr := (.var "n" sz)
  ⟨"encode_script_number", sz, "static ", [(.mk "encoded" "uint8_t *" none (some "9") false), (.named "bits" w64)],
    (.block
      [
        (.declare [(.initialized "n" sz (.convert .integral sz (.num 0 i)))]),
        (.declare
          [
            (.initialized "negative" b
              (.convert .truth b
                (.op "!=" i
                  (.group (.op "&" "unsigned long long" (.load bits) .signBit))
                  (.convert .integral "unsigned long long" (.num 0 i)))))]),
        (.declare
          [
            (.initialized "magnitude" w64
              (.cond w64
                (.convert .integral i (.load negative))
                (.op "-" w64 (.convert .integral w64 (.num 0 i)) (.load bits))
                (.load bits)))]),
        (.forLoop .absent
          (.load magnitude)
          (.update ">>=" w64 w64 magnitude (.num spec.shift i))
          (.eval
            (.op "=" w8
              (.index w8 (.load encoded) (.post "++" sz n))
              (.cast .integral w8 (.load magnitude))))),
        (.branch
          (.op "&&" i
            (.load n)
            (.group
              (.op "&" i
                (.convert .integral i
                  (.load
                    (.index w8
                      (.load encoded)
                      (.op "-" sz (.load n) (.convert .integral sz (.num 1 i))))))
                (.hex spec.byteSign i))))
          (.eval
            (.op "=" w8
              (.index w8 (.load encoded) (.post "++" sz n))
              (.convert .integral w8
                (.cond i (.convert .integral i (.load negative)) (.hex spec.byteSign i) (.num 0 i)))))
          (.branch
            (.load negative)
            (.eval
              (.update "|=" w8 i
                (.index w8 (.load encoded) (.op "-" sz (.load n) (.convert .integral sz (.num 1 i))))
                (.hex spec.byteSign i)))
            .absent)),
        (.ret (.load n))])⟩

def encodeScriptNumber : Program := encodeScriptNumberHandler { shift := 8, byteSign := 0x80 }

def putBool : Program :=
  let m : Expr := (.param "m" "Machine *")
  let dst : Expr := (.param "dst" u)
  let one : Expr := (.var "one" w8)
  let value : Expr := (.param "value" b)
  let word := Expr.var "word" "uint8_t[8]"
  let bytes := List.replicate 7 (Expr.convert .integral w8 (.num 0 i)) ++
    [.convert .integral w8 (.load value)]
  ⟨"put_bool", b, "static ", [(.named "m" "Machine *"), (.named "dst" u), (.named "value" b)],
    (.block
      [
        (.branch (.load (.arrow "deques" "Deques *" (.load m)))
          (.block [
            .declare [.mk "word" "uint8_t[8]" (some (.init "uint8_t[8]" bytes)) (some "8") false],
            .ret (.call b callRsWriteValue [.load m, .load dst,
              .load (.literal "RsSpan" (.init "RsSpan" [
                .convert .noop "const uint8_t *" (.convert .array "uint8_t *" word),
                .sizeOfExpr (.group word)]))])]) .absent),
        (.declare [(.initialized "one" w8 (.convert .integral w8 (.num 1 i)))]),
        (.ret
          (.call b callRsWriteValue
            [
              (.load m),
              (.load dst),
              (.load
                (.literal "RsSpan"
                  (.init "RsSpan"
                    [
                      (.convert .noop "const uint8_t *" (.unary "&" "uint8_t *" one)),
                      (.convert .integral sz
                        (.cond u (.convert .integral i (.load value)) (.num 1 u) (.num 0 u)))])))]))])⟩

/-- Reads shift in the most significant byte first. Writes extract
the least significant byte first. Their traversal orders are opposite. -/
structure WordOrder where
  shift : Nat
  reverseLittle : Bool

def readOrder : WordOrder := ⟨8, true⟩
def writeOrder : WordOrder := ⟨8, false⟩

def WordOrder.address (order : WordOrder) (n index : Nat) (little : Bool) :=
  if little == order.reverseLittle then n - 1 - index else index

private def WordOrder.atIndex (order : WordOrder) (little n index : Expr) : Expr :=
  let fwd := Expr.load index
  let rev := Expr.op "-" sz (.op "-" sz n (.convert .integral sz (.num 1 i))) fwd
  .cond sz (.convert .integral i (.load little))
    (if order.reverseLittle then rev else fwd) (if order.reverseLittle then fwd else rev)

def readUnsignedHandler (order : WordOrder) : Program :=
  let vI : Expr := (.var "i" sz)
  let data : Expr := (.param "data" "RsSpan")
  let value : Expr := (.var "value" w64)
  let little : Expr := (.param "little" b)
  ⟨"read_unsigned", w64, "static ", [(.named "data" "RsSpan"), (.named "little" b)],
    (.block
      [
        (.declare [(.initialized "value" w64 (.convert .integral w64 (.num 0 i)))]),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load (.dot "len" sz data)))
          (.unary "++" sz vI)
          (.eval
            (.op "=" w64 value
              (.op "|" w64
                (.group (.op "<<" w64 (.load value) (.num order.shift i)))
                (.convert .integral w64
                  (.convert .unqual w8
                    (.index "const uint8_t"
                      (.load (.dot "data" "const uint8_t *" data))
                      (order.atIndex little (.load (.dot "len" sz data)) vI)))))))),
        (.ret (.load value))])⟩

def readUnsigned : Program := readUnsignedHandler readOrder

def encodeUnsignedHandler (order : WordOrder) : Program :=
  let vI : Expr := (.var "i" sz)
  let width : Expr := (.param "width" sz)
  let vOut : Expr := (.param "out" "uint8_t *")
  let little : Expr := (.param "little" b)
  let value : Expr := (.param "value" w64)
  ⟨"encode_unsigned", "void", "static ", [(.named "out" "uint8_t *"), (.named "value" w64), (.named "width" sz), (.named "little" b)],
    (.block
      [
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load width))
          (.unary "++" sz vI)
          (.block
            [
              (.eval
                (.op "=" w8
                  (.index w8
                    (.load vOut)
                    (order.atIndex little (.load width) vI))
                  (.cast .integral w8 (.load value)))),
              (.eval (.update ">>=" w64 w64 value (.num order.shift i)))]))])⟩

def encodeUnsigned : Program := encodeUnsignedHandler writeOrder

def writeWord : Program :=
  let vOut : Expr := (.var "out" "uint8_t[8]")
  let value : Expr := (.param "value" w64)
  let m : Expr := (.param "m" "Machine *")
  let dst : Expr := (.param "dst" u)
  ⟨"write_word", b, "static ", [(.named "m" "Machine *"), (.named "dst" u), (.named "value" w64)],
    (.block
      [
        (.declare [(.mk "out" "uint8_t[8]" none (some "8") false)]),
        (.eval
          (.call "void" callEncodeUnsigned
            [
              (.convert .array "uint8_t *" vOut),
              (.load value),
              (.sizeOfExpr (.group vOut)),
              (.convert .truth b .no)])),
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
                      (.sizeOfExpr (.group vOut))])))]))])⟩

def wordBoundaryHandler (spec : WordBoundarySpec) : Program :=
  let kind : Expr := (.param "kind" u)
  let m : Expr := (.param "m" "Machine *")
  let input : Expr := (.var "input" "RsSpan")
  let dst : Expr := (.param "dst" u)
  let value : Expr := (.var "value" w64)
  let r : Expr := (.param "r" "Reader *")
  let size : Expr := (.var "size" sz)
  let arrayTy := s!"uint8_t[{spec.capacity}]"
  let vOut : Expr := .var "out" arrayTy
  let short : Expr := if spec.shortLimit == 65535 then .maxVal 16 else .num spec.shortLimit i
  let wide : Expr := if spec.wideLimit == 4294967295 then .maxVal 32 else .num spec.wideLimit u
  let format : Expr := (.var "format" w8)
  let remaining : Expr := (.var "remaining" w64)
  ⟨"word_boundary", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "kind" u), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "input" "RsSpan")]),
        (.declare [(.named "value" w64)]),
        (.declare [(.mk "out" arrayTy none (some (toString spec.capacity)) false), (.named "format" w8)]),
        (.declare [(.named "size" sz)]),
        (.branch
          (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_LOAD32")))
          (.ret
            (.convert .truth b
              (.op "&&" i
                (.op "&&" i
                  (.convert .integral i
                    (.call b callDebit [(.load m), (.convert .integral sz (.num 1 i))]))
                  (.convert .integral i
                    (.call b callRsTake
                      [
                        (.unary "&" "Reader *" (.arrow "stream" "Reader" (.load m))),
                        (.convert .integral sz (.num spec.narrow i)),
                        (.unary "&" "RsSpan *" input)])))
                (.convert .integral i
                  (.call b callWriteWord
                    [
                      (.load m),
                      (.load dst),
                      (.call w64 callReadUnsigned [(.load input), (.convert .truth b .yes)])])))))
          .absent),
        (.branch
          (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_LOADCOMPACT")))
          (.ret
            (.convert .truth b
              (.op "&&" i
                (.op "&&" i
                  (.convert .integral i
                    (.call b callRsCompact
                      [
                        (.unary "&" "Reader *" (.arrow "stream" "Reader" (.load m))),
                        (.unary "&" "uint64_t *" value)]))
                  (.convert .integral i
                    (.call b callDebit
                      [
                        (.load m),
                        (.convert .integral sz
                          (.op "+" i
                            (.num 1 i)
                            (.group (.op ">" i (.load value) (.convert .integral w64 wide)))))])))
                (.convert .integral i (.call b callWriteWord [(.load m), (.load dst), (.load value)])))))
          .absent),
        (.branch
          (.unary "!" i (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" input)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_PACKCOMPACT")))
          (.block
            [
              (.branch
                (.op "!=" i (.load (.dot "len" sz input)) (.convert .integral sz (.num spec.width i)))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.op "=" w64 value
                  (.call w64 callReadUnsigned [(.load input), (.convert .truth b .no)]))),
              (.branch
                (.op "<" i (.load value) (.convert .integral w64 (.num spec.compactTag i)))
                (.block
                  [
                    (.eval (.op "=" sz size (.convert .integral sz (.num 1 i)))),
                    (.eval
                      (.op "=" w8
                        (.index w8 (.convert .array "uint8_t *" vOut) (.num 0 i))
                        (.cast .integral w8 (.load value))))])
                (.block
                  [
                    (.eval
                      (.op "=" sz size
                        (.convert .integral sz
                          (.cond i
                            (.op "<=" i (.load value) (.convert .integral w64 short))
                            (.num 3 i)
                            (.cond i
                              (.op "<=" i (.load value) (.convert .integral w64 wide))
                              (.num 5 i)
                              (.num 9 i)))))),
                    (.eval
                      (.op "=" w8
                        (.index w8 (.convert .array "uint8_t *" vOut) (.num 0 i))
                        (.convert .integral w8
                          (.cond i
                            (.op "==" i (.load size) (.convert .integral sz (.num 3 i)))
                            (.num spec.compactTag i)
                            (.cond i
                              (.op "==" i (.load size) (.convert .integral sz (.num 5 i)))
                              (.num 254 i)
                              (.num 255 i)))))),
                    (.eval
                      (.call "void" callEncodeUnsigned
                        [
                          (.op "+" "uint8_t *" (.convert .array "uint8_t *" vOut) (.num 1 i)),
                          (.load value),
                          (.op "-" sz (.load size) (.convert .integral sz (.num 1 i))),
                          (.convert .truth b .yes)]))])),
              (.ret
                (.convert .truth b
                  (.op "&&" i
                    (.convert .integral i
                      (.call b callDebit
                        [
                          (.load m),
                          (.call sz callUnits [(.load size), (.convert .integral sz (.num spec.width i))])]))
                    (.convert .integral i
                      (.call b callRsWriteValue
                        [
                          (.load m),
                          (.load dst),
                          (.load
                            (.literal "RsSpan"
                              (.init "RsSpan"
                                [
                                  (.convert .noop "const uint8_t *"
                                    (.convert .array "uint8_t *" vOut)),
                                  (.load size)])))])))))])
          .absent),
        (.branch
          (.op "||" i
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" format)]))
            (.op ">" i (.convert .integral i (.load format)) (.num spec.lastFormat i)))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_UNPACK")))
          (.block
            [
              (.branch
                (.op "==" i (.convert .integral i (.load format)) (.num 0 i))
                (.block
                  [
                    (.branch
                      (.unary "!" i
                        (.call b callScriptNumber [(.load input), (.unary "&" "uint64_t *" value)]))
                      (.ret (.convert .truth b .no))
                      .absent),
                    (.eval
                      (.op "=" sz size
                        (.call sz callEncodeScriptNumber
                          [(.convert .array "uint8_t *" vOut), (.load value)]))),
                    (.branch
                      (.op "||" i
                        (.op "!=" i (.load size) (.load (.dot "len" sz input)))
                        (.group
                          (.op "&&" i
                            (.load size)
                            (.call i callMemcmp
                              [
                                (.convert .bit "const void *" (.convert .array "uint8_t *" vOut)),
                                (.convert .bit "const void *"
                                  (.load (.dot "data" "const uint8_t *" input))),
                                (.load size)]))))
                      (.ret (.convert .truth b .no))
                      .absent)])
                (.block
                  [
                    (.branch
                      (.op ">" i (.load (.dot "len" sz input)) (.convert .integral sz (.num spec.width i)))
                      (.ret (.convert .truth b .no))
                      .absent),
                    (.eval
                      (.op "=" w64 value
                        (.call w64 callReadUnsigned
                          [
                            (.load input),
                            (.convert .truth b
                              (.op "==" i (.convert .integral i (.load format)) (.num 1 i)))])))])),
              (.ret
                (.convert .truth b
                  (.op "&&" i
                    (.convert .integral i
                      (.call b callDebit
                        [
                          (.load m),
                          (.convert .integral sz
                            (.op "+" i
                              (.num 1 i)
                              (.group
                                (.op ">" i
                                  (.load (.dot "len" sz input))
                                  (.convert .integral sz (.num spec.width i))))))]))
                    (.convert .integral i
                      (.call b callWriteWord [(.load m), (.load dst), (.load value)])))))])
          .absent),
        (.branch
          (.op "!=" i (.load (.dot "len" sz input)) (.convert .integral sz (.num spec.width i)))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.op "=" w64 value (.call w64 callReadUnsigned [(.load input), (.convert .truth b .no)]))),
        (.branch
          (.op "==" i (.convert .integral i (.load format)) (.num 0 i))
          (.block
            [
              (.eval
                (.op "=" sz size
                  (.call sz callEncodeScriptNumber
                    [(.convert .array "uint8_t *" vOut), (.load value)])))])
          (.block
            [
              (.eval (.op "=" sz size (.convert .integral sz (.num 0 i)))),
              (.forLoop
                (.declare [(.initialized "remaining" w64 (.load value))])
                (.load remaining)
                (.update ">>=" w64 w64 remaining (.num spec.width i))
                (.eval (.unary "++" sz size))),
              (.eval
                (.call "void" callEncodeUnsigned
                  [
                    (.convert .array "uint8_t *" vOut),
                    (.load value),
                    (.load size),
                    (.convert .truth b (.op "==" i (.convert .integral i (.load format)) (.num 1 i)))]))])),
        (.ret
          (.convert .truth b
            (.op "&&" i
              (.convert .integral i
                (.call b callDebit
                  [
                    (.load m),
                    (.convert .integral sz
                      (.op "+" i
                        (.num 1 i)
                        (.group (.op ">" i (.load size) (.convert .integral sz (.num spec.width i))))))]))
              (.convert .integral i
                (.call b callRsWriteValue
                  [
                    (.load m),
                    (.load dst),
                    (.load
                      (.literal "RsSpan"
                        (.init "RsSpan"
                          [
                            (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" vOut)),
                            (.load size)])))])))))])⟩

def wordBoundary : Program := wordBoundaryHandler {
  narrow := 4, width := 8, shortLimit := 65535, wideLimit := 4294967295
  compactTag := 253, lastFormat := 2, capacity := 9 }

def productHigh : Program :=
  let a : Expr := (.param "a" w64)
  let vB : Expr := (.param "b" w64)
  let ah : Expr := (.var "ah" w64)
  let bl : Expr := (.var "bl" w64)
  let al : Expr := (.var "al" w64)
  let bh : Expr := (.var "bh" w64)
  let mid : Expr := (.var "mid" w64)
  ⟨"product_high", w64, "static ", [(.named "a" w64), (.named "b" w64)],
    (.block
      [
        (.declare
          [
            (.initialized "al" w64 (.convert .integral w64 (.cast .integral w32 (.load a)))),
            (.initialized "ah" w64 (.op ">>" w64 (.load a) (.num 32 i)))]),
        (.declare
          [
            (.initialized "bl" w64 (.convert .integral w64 (.cast .integral w32 (.load vB)))),
            (.initialized "bh" w64 (.op ">>" w64 (.load vB) (.num 32 i)))]),
        (.declare
          [
            (.initialized "mid" w64
              (.op "+" w64
                (.op "*" w64 (.load ah) (.load bl))
                (.group (.op ">>" w64 (.group (.op "*" w64 (.load al) (.load bl))) (.num 32 i)))))]),
        (.ret
          (.op "+" w64
            (.op "+" w64
              (.op "*" w64 (.load ah) (.load bh))
              (.group (.op ">>" w64 (.load mid) (.num 32 i))))
            (.group
              (.op ">>" w64
                (.group
                  (.op "+" w64
                    (.op "*" w64 (.load al) (.load bh))
                    (.convert .integral w64 (.cast .integral w32 (.load mid)))))
                (.num 32 i)))))])⟩

def numericOperand : Program :=
  let r : Expr := (.param "r" "Reader *")
  let selector : Expr := (.var "selector" w8)
  let m : Expr := (.param "m" "Machine *")
  let bytes : Expr := (.var "bytes" "RsSpan")
  let vOut : Expr := (.param "out" "uint64_t *")
  ⟨"numeric_operand", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "out" "uint64_t *")],
    (.block
      [
        (.declare [(.named "selector" w8)]),
        (.declare [(.named "bytes" "RsSpan")]),
        (.branch
          (.op "||" i
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" selector)]))
            (.unary "!" i
              (.call b callRsSource [(.load m), (.load selector), (.unary "&" "RsSpan *" bytes)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "&&" i
            (.group
              (.op "||" i
                (.op "<" i (.convert .integral i (.load selector)) (.enumVal "RS_REGISTERS"))
                (.group
                  (.op "&&" i
                    (.op ">=" i (.convert .integral i (.load selector)) (.hex 0x40 i))
                    (.op "<=" i (.convert .integral i (.load selector)) (.hex 0x7f i))))))
            (.op "!=" i (.load (.dot "len" sz bytes)) (.convert .integral sz (.num 8 i))))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.op "=" w64
            (.unary "*" w64 (.load vOut))
            (.cond w64
              (.op "&&" i
                (.op ">=" i (.convert .integral i (.load selector)) (.hex 0x20 i))
                (.op "<" i (.convert .integral i (.load selector)) (.hex 0x30 i)))
              (.convert .integral w64 (.num 0 i))
              (.call w64 callReadUnsigned [(.load bytes), (.convert .truth b .no)])))),
        (.ret (.convert .truth b .yes))])⟩

def arithmetic : Program :=
  let kind : Expr := (.param "kind" u)
  let r : Expr := (.param "r" "Reader *")
  let high : Expr := (.var "high" w8)
  let m : Expr := (.param "m" "Machine *")
  let x : Expr := (.var "x" w64)
  let y : Expr := (.var "y" w64)
  let dst : Expr := (.param "dst" u)
  ⟨"arithmetic", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "kind" u), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "x" w64), (.named "y" w64)]),
        (.declare [(.initialized "high" w8 (.convert .integral w8 (.num 0 i)))]),
        (.branch
          (.op "&&" i
            (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_MUL")))
            (.group
              (.op "||" i
                (.op "||" i
                  (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" high)]))
                  (.op ">" i (.convert .integral i (.load high)) (.num 15 i)))
                (.unary "!" i (.call b callDebit [(.load m), (.convert .integral sz (.num 1 i))])))))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "||" i
            (.unary "!" i
              (.call b callNumericOperand [(.load m), (.load r), (.unary "&" "uint64_t *" x)]))
            (.unary "!" i
              (.call b callNumericOperand [(.load m), (.load r), (.unary "&" "uint64_t *" y)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.switch
          (.load kind)
          (.block
            [
              (.label
                (.enumVal "P_ADD")
                (.ret
                  (.call b callWriteWord [(.load m), (.load dst), (.op "+" w64 (.load x) (.load y))]))),
              (.label
                (.enumVal "P_SUB")
                (.ret
                  (.call b callWriteWord [(.load m), (.load dst), (.op "-" w64 (.load x) (.load y))]))),
              (.label
                (.enumVal "P_NUMEQUAL")
                (.ret
                  (.call b callPutBool
                    [(.load m), (.load dst), (.convert .truth b (.op "==" i (.load x) (.load y)))]))),
              (.label
                (.enumVal "P_LT")
                (.ret
                  (.call b callPutBool
                    [
                      (.load m),
                      (.load dst),
                      (.convert .truth b
                        (.cond i (.load (.arrow "deques" "Deques *" (.load m)))
                          (.op "<" i (.load x) (.load y))
                          (.op "<" i
                            (.group (.op "^" "unsigned long long" (.load x) .signBit))
                            (.group (.op "^" "unsigned long long" (.load y) .signBit)))))]))),
              (.label
                (.enumVal "P_MUL")
                (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.convert .integral i
                        (.call b callWriteWord
                          [
                            (.load m),
                            (.convert .integral u (.load high)),
                            (.call w64 callProductHigh [(.load x), (.load y)])]))
                      (.convert .integral i
                        (.call b callWriteWord
                          [(.load m), (.load dst), (.op "*" w64 (.load x) (.load y))])))))),
              (.fallback (.ret (.convert .truth b .no)))]))])⟩

def truthHandler (sign : UInt8) : Program :=
  let vI : Expr := (.var "i" sz)
  let a : Expr := (.param "a" "RsSpan")
  ⟨"truth", b, "static ", [(.named "a" "RsSpan"), (.named "packed" b)],
    (.block
      [
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load (.dot "len" sz a)))
          (.unary "++" sz vI)
          (.block
            [
              (.branch
                (.op "&&" i
                  (.convert .integral i
                    (.convert .unqual w8
                      (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" a)) (.load vI))))
                  (.group
                    (.op "||" i
                      (.op "||" i (.convert .integral i (.load (.param "packed" b)))
                        (.op "<" i
                          (.op "+" sz (.load vI) (.convert .integral sz (.num 1 i)))
                          (.load (.dot "len" sz a))))
                      (.op "!=" i
                        (.convert .integral i
                          (.convert .unqual w8
                            (.index "const uint8_t"
                              (.load (.dot "data" "const uint8_t *" a))
                              (.load vI))))
                        (.hex sign.toNat i)))))
                (.ret (.convert .truth b .yes))
                .absent)])),
        (.ret (.convert .truth b .no))])⟩

def truth : Program := truthHandler 0x80

private def operator : ByteOperator → String
  | .xor => "^"
  | .and => "&"
  | .or => "|"

def byteopHandler (spec : ByteOpSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let a : Expr := (.var "a" "RsSpan")
  let kind : Expr := (.param "kind" u)
  let vB : Expr := (.var "b" "RsSpan")
  let vI : Expr := (.var "i" sz)
  let len : Expr := (.var "len" sz)
  let result : Expr := (.var "result" "uint8_t[520]")
  let x : Expr := (.var "x" w8)
  let y : Expr := (.var "y" w8)
  let dst : Expr := (.param "dst" u)
  ⟨"byteop", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "kind" u), (.named "dst" u)],
    (.block
      [
        (.declare
          [
            (.named "a" "RsSpan"),
            (.initialized "b" "RsSpan"
              (.init "RsSpan" [(.convert .nullPtr "const uint8_t *" (.num 0 i)), (.zero sz)]))]),
        (.declare [(.mk "result" "uint8_t[520]" none (some "520") false)]),
        (.branch
          (.unary "!" i (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "&&" i
            (.op "<=" i (.load kind) (.convert .integral u (.enumVal "P_OR")))
            (.unary "!" i (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" vB)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.unary "!" i
            (.call b callDebit
              [
                (.load m),
                (.call sz callUnits
                  [
                    (.op "+" sz (.load (.dot "len" sz a)) (.load (.dot "len" sz vB))),
                    (.convert .integral sz (.num spec.divisor i))])]))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "len" sz
              (.cond sz
                (.op ">" i (.load (.dot "len" sz a)) (.load (.dot "len" sz vB)))
                (.load (.dot "len" sz a))
                (.load (.dot "len" sz vB))))]),
        (.branch
          (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_BYTEREV")))
          (.block
            [
              (.forLoop
                (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
                (.op "<" i (.load vI) (.load len))
                (.unary "++" sz vI)
                (.eval
                  (.op "=" w8
                    (.index w8 (.convert .array "uint8_t *" result) (.load vI))
                    (.convert .unqual w8
                      (.index "const uint8_t"
                        (.load (.dot "data" "const uint8_t *" a))
                        (.op "-" sz
                          (.op "-" sz (.load len) (.convert .integral sz (.num spec.fromEnd i)))
                          (.load vI)))))))])
          (.branch
            (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_INVERT")))
            (.block
              [
                (.forLoop
                  (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
                  (.op "<" i (.load vI) (.load len))
                  (.unary "++" sz vI)
                  (.eval
                    (.op "=" w8
                      (.index w8 (.convert .array "uint8_t *" result) (.load vI))
                      (.cast .integral w8
                        (.unary "~" i
                          (.convert .integral i
                            (.convert .unqual w8
                              (.index "const uint8_t"
                                (.load (.dot "data" "const uint8_t *" a))
                                (.load vI)))))))))])
            (.block
              [
                (.forLoop
                  (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
                  (.op "<" i (.load vI) (.load len))
                  (.unary "++" sz vI)
                  (.block
                    [
                      (.declare
                        [
                          (.initialized "x" w8
                            (.convert .integral w8
                              (.cond i
                                (.op "<" i (.load vI) (.load (.dot "len" sz a)))
                                (.convert .integral i
                                  (.convert .unqual w8
                                    (.index "const uint8_t"
                                      (.load (.dot "data" "const uint8_t *" a))
                                      (.load vI))))
                                (.num spec.padA.toNat i))))]),
                      (.declare
                        [
                          (.initialized "y" w8
                            (.convert .integral w8
                              (.cond i
                                (.op "<" i (.load vI) (.load (.dot "len" sz vB)))
                                (.convert .integral i
                                  (.convert .unqual w8
                                    (.index "const uint8_t"
                                      (.load (.dot "data" "const uint8_t *" vB))
                                      (.load vI))))
                                (.num spec.padB.toNat i))))]),
                      (.switch
                        (.load kind)
                        (.block
                          [
                            (.label
                              (.enumVal "P_XOR")
                              (.eval
                                (.op "=" w8
                                  (.index w8 (.convert .array "uint8_t *" result) (.load vI))
                                  (.convert .integral w8
                                    (.op (operator spec.xor) i
                                      (.convert .integral i (.load x))
                                      (.convert .integral i (.load y))))))),
                            .stop,
                            (.label
                              (.enumVal "P_AND")
                              (.eval
                                (.op "=" w8
                                  (.index w8 (.convert .array "uint8_t *" result) (.load vI))
                                  (.convert .integral w8
                                    (.op (operator spec.and) i
                                      (.convert .integral i (.load x))
                                      (.convert .integral i (.load y))))))),
                            .stop,
                            (.label
                              (.enumVal "P_OR")
                              (.eval
                                (.op "=" w8
                                  (.index w8 (.convert .array "uint8_t *" result) (.load vI))
                                  (.convert .integral w8
                                    (.op (operator spec.or) i
                                      (.convert .integral i (.load x))
                                      (.convert .integral i (.load y))))))),
                            .stop,
                            (.fallback (.ret (.convert .truth b .no)))]))]))]))),
        (.ret
          (.call b callRsWriteValue
            [
              (.load m),
              (.load dst),
              (.load
                (.literal "RsSpan"
                  (.init "RsSpan"
                    [
                      (.convert .noop "const uint8_t *" (.convert .array "uint8_t *" result)),
                      (.load len)])))]))])⟩

def byteop : Program := byteopHandler {
  divisor := 8, fromEnd := 1, padA := 0, padB := 0
  xor := .xor, and := .and, or := .or }

def loadCurveHandler (spec : CurveLoadSpec) : Program :=
  let r : Expr := (.param "r" "Reader *")
  let width : Expr := (.var "width" w8)
  let id : Expr := (.var "id" w64)
  let m : Expr := (.param "m" "Machine *")
  let fields : Expr := (.var "fields" "RsSpan")
  let start : Expr := (.var "start" sz)
  let descriptor : Expr := (.var "descriptor" "RsSpan")
  let limbs : Expr := (.var "limbs" sz)
  ⟨"load_curve", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *")],
    (.block
      [
        (.declare [(.initialized "start" sz (.load (.arrow "pos" sz (.load r))))]),
        (.declare [(.named "width" w8)]),
        (.branch
          (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" width)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "==" i (.convert .integral i (.load width)) (.num 0 i))
          (.block
            [
              (.declare [(.named "id" w64)]),
              (.branch
                (.op "||" i
                  (.unary "!" i (.call b callRsCompact [(.load r), (.unary "&" "uint64_t *" id)]))
                  (.op ">" i (.load id) (.convert .integral w64 (.num spec.maxId i))))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.op "=" "RsCurve"
                  (.arrow "curve" "RsCurve" (.load m))
                  (.load
                    (.literal "RsCurve"
                      (.init "RsCurve"
                        [
                          (.designator ".id" (.cast .integral i (.load id))),
                          (.designator ".width"
                            (.cond u
                              (.op "==" i (.load id) (.convert .integral w64 (.num 0 i)))
                              (.num spec.secpWidth u)
                              (.num spec.p521Width u))),
                          (.zero "RsSpan")]))))),
              (.ret (.convert .truth b .yes))])
          .absent),
        (.declare [(.named "fields" "RsSpan")]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op ">" i (.convert .integral i (.load width)) (.num spec.maxWidth i))
              (.unary "!" i
                (.call b callRsTake
                  [
                    (.load r),
                    (.convert .integral sz
                      (.op "*" u (.num spec.fields u) (.convert .integral u (.load width)))),
                    (.unary "&" "RsSpan *" fields)])))
            (.op "==" i
              (.convert .integral i
                (.convert .unqual w8
                  (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" fields)) (.num 0 i))))
              (.num 0 i)))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "descriptor" "RsSpan"
              (.init "RsSpan"
                [
                  (.op "+" "const uint8_t *"
                    (.load (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" (.load r))))
                    (.load start)),
                  (.op "+" sz (.convert .integral sz (.num 1 i)) (.load (.dot "len" sz fields)))]))]),
        (.declare
          [
            (.initialized "limbs" sz
              (.call sz callUnits
                [(.convert .integral sz (.load width)), (.convert .integral sz (.num 8 i))]))]),
        (.branch
          (.unary "!" i
            (.call b callDebit
              [
                (.load m),
                (.op "+" sz
                  (.call sz callUnits
                    [(.load (.dot "len" sz descriptor)), (.convert .integral sz (.num 8 i))])
                  (.op "*" sz
                    (.op "*" sz (.convert .integral sz (.num spec.fieldFactor i)) (.load limbs))
                    (.load limbs)))]))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "||" i
            (.unary "!" i
              (.convert .unqual "_Bool (*)(void *, RsSpan)"
                (.arrow "domain" "_Bool (*const)(void *, RsSpan)"
                  (.load (.arrow "v" "const RsVerifier *" (.load m))))))
            (.unary "!" i
              (.call b
                (.convert .unqual "_Bool (*)(void *, RsSpan)"
                  (.arrow "domain" "_Bool (*const)(void *, RsSpan)"
                    (.load (.arrow "v" "const RsVerifier *" (.load m)))))
                [
                  (.convert .unqual "void *"
                    (.arrow "user" "void *const" (.load (.arrow "v" "const RsVerifier *" (.load m))))),
                  (.load descriptor)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.op "=" "RsCurve"
            (.arrow "curve" "RsCurve" (.load m))
            (.load
              (.literal "RsCurve"
                (.init "RsCurve"
                  [
                    (.designator ".id" (.unary "-" i (.num 1 i))),
                    (.designator ".width" (.convert .integral u (.load width))),
                    (.designator ".descriptor" (.load descriptor))]))))),
        (.ret (.convert .truth b .yes))])⟩

def loadCurve : Program := loadCurveHandler {
  maxId := 1, secpWidth := 32, p521Width := 66, maxWidth := 66, fields := 6, fieldFactor := 4 }

def schnorrHandler (spec : SchnorrSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let pk : Expr := (.var "pk" "RsSpan")
  let sig : Expr := (.var "sig" "RsSpan")
  let msg : Expr := (.var "msg" "RsSpan")
  let w : Expr := (.var "w" sz)
  let limbs : Expr := (.var "limbs" sz)
  let fixedLimbs : Expr := (.var "fixed_limbs" sz)
  let price : Expr := (.var "price" sz)
  let measured : Expr := (.var "measured" sz)
  let valid : Expr := (.var "valid" b)
  let dst : Expr := (.param "dst" u)
  let operand : SignatureOperand → Expr
    | .key => .load pk
    | .signature => .load sig
    | .message => .load msg
  ⟨"schnorr", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "pk" "RsSpan"), (.named "sig" "RsSpan"), (.named "msg" "RsSpan")]),
        (.declare [(.named "valid" b)]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.unary "!" i
                (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" pk)]))
              (.unary "!" i
                (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" sig)])))
            (.unary "!" i (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" msg)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "w" sz
              (.convert .integral sz (.load (.dot "width" u (.arrow "curve" "RsCurve" (.load m))))))]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op "!=" i (.load (.dot "len" sz pk)) (.load w))
              (.op "!=" i
                (.load (.dot "len" sz sig))
                (.op "*" sz (.convert .integral sz (.num spec.signatureFactor i)) (.load w))))
            (.op "!=" i (.load (.dot "len" sz msg)) (.convert .integral sz (.num spec.messageWidth i))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "limbs" sz
              (.call sz callUnits [(.load w), (.convert .integral sz (.num spec.limbWidth i))]))]),
        (.declare
          [
            (.initialized "price" sz
              (.op "*" sz
                (.op "*" sz
                  (.group
                    (.op "+" sz
                      (.op "*" sz (.convert .integral sz (.num spec.factor i)) (.load w))
                      (.convert .integral sz (.num spec.bias i))))
                  (.load limbs))
                (.load limbs)))]),
        (.declare
          [
            (.initialized "fixed_limbs" sz
              (.call sz callUnits [(.load w), (.convert .integral sz (.num spec.fixedLimbWidth i))]))]),
        (.declare
          [
            (.initialized "measured" sz
              (.op "+" sz
                (.convert .integral sz (.num spec.fixedBase i))
                (.op "*" sz
                  (.load w)
                  (.group
                    (.op "+" sz
                      (.convert .integral sz (.num spec.fixedWidthFactor i))
                      (.op "*" sz
                        (.op "*" sz (.convert .integral sz (.num spec.fixedLimbFactor i)) (.load fixedLimbs))
                        (.load fixedLimbs)))))))]),
        (.branch
          (.op "<" i (.load price) (.load measured))
          (.eval (.op "=" sz price (.load measured)))
          .absent),
        (.branch
          (.op "==" i (.load (.dot "id" i (.arrow "curve" "RsCurve" (.load m)))) (.num 0 i))
          (.eval (.op "=" sz price (.convert .integral sz (.num spec.secpPrice i))))
          .absent),
        (.branch
          (.op "==" i (.load (.dot "id" i (.arrow "curve" "RsCurve" (.load m)))) (.num 1 i))
          (.eval (.op "=" sz price (.convert .integral sz (.num spec.p521Price i))))
          .absent),
        (.ret
          (.convert .truth b
            (.op "&&" i
              (.op "&&" i
                (.op "&&" i
                  (.convert .integral i (.call b callDebit [(.load m), (.load price)]))
                  (.convert .unqual "_Bool (*)(void *, const RsCurve *, RsSpan, RsSpan, RsSpan, _Bool *)"
                    (.arrow "schnorr" "_Bool (*const)(void *, const RsCurve *, RsSpan, RsSpan, RsSpan, _Bool *)"
                      (.load (.arrow "v" "const RsVerifier *" (.load m))))))
                (.convert .integral i
                  (.call b
                    (.convert .unqual "_Bool (*)(void *, const RsCurve *, RsSpan, RsSpan, RsSpan, _Bool *)"
                      (.arrow "schnorr" "_Bool (*const)(void *, const RsCurve *, RsSpan, RsSpan, RsSpan, _Bool *)"
                        (.load (.arrow "v" "const RsVerifier *" (.load m)))))
                    [
                      (.convert .unqual "void *"
                        (.arrow "user" "void *const"
                          (.load (.arrow "v" "const RsVerifier *" (.load m))))),
                      (.convert .noop "const RsCurve *"
                        (.unary "&" "RsCurve *" (.arrow "curve" "RsCurve" (.load m)))),
                      operand spec.first,
                      operand spec.second,
                      operand spec.third,
                      (.unary "&" "_Bool *" valid)])))
              (.convert .integral i (.call b callPutBool [(.load m), (.load dst), (.load valid)])))))])⟩

def schnorr : Program := schnorrHandler {
  signatureFactor := 2, messageWidth := 32, limbWidth := 8, factor := 10, bias := 4
  fixedLimbWidth := 4, fixedBase := 199, fixedWidthFactor := 50, fixedLimbFactor := 4
  secpPrice := 199, p521Price := 2999
  first := .key, second := .signature, third := .message }

def timelockHandler (spec : TimelockSpec) : Program :=
  let param : Expr := (.param "param" "RsSpan")
  let amount : Expr := (.var "amount" w64)
  let v : Expr := (.param "v" "const RsVerifier *")
  let mode : Expr := (.param "mode" u)
  let s : Expr := (.var "s" w32)
  let threshold : Expr := (.var "threshold" "const uint32_t")
  ⟨"timelock", b, "static ", [(.named "v" "const RsVerifier *"), (.named "mode" u), (.named "param" "RsSpan")],
    (.block
      [
        (.declare [(.named "amount" w64)]),
        (.branch
          (.op ">" i (.load (.dot "len" sz param)) (.convert .integral sz (.num spec.bytes i)))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "&&" i
            (.op "&&" i
              (.load (.dot "len" sz param))
              (.op "==" i
                (.group
                  (.op "&" i
                    (.convert .integral i
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load (.dot "data" "const uint8_t *" param))
                          (.op "-" sz
                            (.load (.dot "len" sz param))
                            (.convert .integral sz (.num 1 i))))))
                    (.hex spec.magnitudeMask i)))
                (.num 0 i)))
            (.group
              (.op "||" i
                (.op "==" i (.load (.dot "len" sz param)) (.convert .integral sz (.num 1 i)))
                (.unary "!" i
                  (.group
                    (.op "&" i
                      (.convert .integral i
                        (.convert .unqual w8
                          (.index "const uint8_t"
                            (.load (.dot "data" "const uint8_t *" param))
                            (.op "-" sz
                              (.load (.dot "len" sz param))
                              (.convert .integral sz (.num 2 i))))))
                      (.hex spec.signMask i)))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "||" i
            (.unary "!" i
              (.call b callScriptNumber [(.load param), (.unary "&" "uint64_t *" amount)]))
            (.group (.op "&" "unsigned long long" (.load amount) .signBit)))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "s" w32
              (.convert .unqual w32 (.arrow "sequence" "const uint32_t" (.load v))))]),
        (.declare
          [(.initialized "threshold" "const uint32_t" (.convert .integral w32 (.num spec.threshold i)))]),
        (.switch
          (.load mode)
          (.block
            [
              (.label
                (.enumVal "P_ABS_HEIGHT")
                (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.op "&&" i
                        (.op "!=" i (.load s) (.maxVal 32))
                        (.op "<=" i
                          (.load amount)
                          (.convert .integral w64
                            (.convert .unqual w32 (.arrow "lock_time" "const uint32_t" (.load v))))))
                      (.op "<" i
                        (.convert .unqual w32 (.arrow "lock_time" "const uint32_t" (.load v)))
                        (.convert .unqual w32 threshold)))))),
              (.label
                (.enumVal "P_ABS_TIME")
                (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.op "&&" i
                        (.op "!=" i (.load s) (.maxVal 32))
                        (.op "<=" i
                          (.convert .integral w64 (.convert .unqual w32 threshold))
                          (.load amount)))
                      (.op "<=" i
                        (.load amount)
                        (.convert .integral w64
                          (.convert .unqual w32 (.arrow "lock_time" "const uint32_t" (.load v))))))))),
              (.label
                (.enumVal "P_REL_BLOCKS")
                (.label
                  (.enumVal "P_REL_TIME512")
                  (.ret
                    (.convert .truth b
                      (.op "&&" i
                        (.op "&&" i
                          (.op "&&" i
                            (.op ">=" i
                              (.convert .unqual w32 (.arrow "version" "const uint32_t" (.load v)))
                              (.convert .integral w32 (.num spec.version i)))
                            (.unary "!" i
                              (.group
                                (.op "&" u
                                  (.load s)
                                  (.group (.op "<<" u (.group .one32) (.num spec.disable i)))))))
                          (.op "==" i
                            (.group
                              (.op "&" w32
                                (.group (.op ">>" w32 (.load s) (.num spec.clock i)))
                                (.convert .integral w32 (.num 1 i))))
                            (.cast .integral u
                              (.group
                                (.op "==" i
                                  (.load mode)
                                  (.convert .integral u (.enumVal "P_REL_TIME512")))))))
                        (.op "<=" i
                          (.load amount)
                          (.convert .integral w64
                            (.group (.op "&" w32 (.load s) (.convert .integral w32 (.hex spec.unitsMask i))))))))))),
              (.fallback (.ret (.convert .truth b .no)))]))])⟩

def timelock : Program := timelockHandler {
  bytes := 5, magnitudeMask := 0x7f, signMask := 0x80, threshold := 500000000
  version := 2, disable := 31, clock := 22, unitsMask := 0xffff }

def rsPolicyOp : Program :=
  let kind : Expr := (.param "kind" u)
  let r : Expr := (.param "r" "Reader *")
  let m : Expr := (.param "m" "Machine *")
  let input : Expr := (.var "input" "Reader *")
  let n : Expr := (.var "n" w64)
  let a : Expr := (.var "a" "RsSpan")
  let dst : Expr := (.param "dst" u)
  let vB : Expr := (.var "b" "RsSpan")
  let value : Expr := (.var "value" b)
  let deques := Expr.load (.arrow "deques" "Deques *" (.load m))
  let position := Expr.arrow "pos" sz (.load r)
  let inputBytes := Expr.arrow "bytes" "RsSpan" (.load r)
  let test := fun x => Expr.call b callTruth [.load x,
    .convert .truth b (.op "!=" i deques (.convert .bit "Deques *" .null))]
  ⟨"rs_policy_op", b, "", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "kind" u), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "a" "RsSpan"), (.named "b" "RsSpan")]),
        (.declare [(.named "n" w64)]),
        (.declare [(.named "value" b)]),
        (.switch
          (.load kind)
          (.block
            [
              (.label
                (.enumVal "P_CONST")
                (.label
                  (.enumVal "P_ARG")
                  (.block
                    [
                      (.declare
                        [
                          (.initialized "input" "Reader *"
                            (.cond "Reader *"
                              (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_CONST")))
                              (.load r)
                              (.unary "&" "Reader *" (.arrow "stream" "Reader" (.load m)))))]),
                      (.ret
                        (.convert .truth b
                          (.op "&&" i
                            (.op "&&" i
                              (.op "&&" i
                                (.op "&&" i
                                  (.convert .integral i
                                    (.call b callRsCompact
                                      [(.load input), (.unary "&" "uint64_t *" n)]))
                                  (.op "<=" i (.load n) (.convert .integral w64 (.num 520 i))))
                                (.convert .integral i
                                  (.call b callDebit
                                    [
                                      (.load m),
                                      (.call sz callUnits
                                        [
                                          (.cast .integral sz (.load n)),
                                          (.convert .integral sz (.num 8 i))])])))
                              (.convert .integral i
                                (.call b callRsTake
                                  [
                                    (.load input),
                                    (.cast .integral sz (.load n)),
                                    (.unary "&" "RsSpan *" a)])))
                            (.convert .integral i
                              (.call b callRsWriteValue [(.load m), (.load dst), (.load a)])))))]))),
              (.label
                (.enumVal "P_LOAD32")
                (.label
                  (.enumVal "P_LOADCOMPACT")
                  (.label
                    (.enumVal "P_PACKCOMPACT")
                    (.label
                      (.enumVal "P_PACK")
                      (.label
                        (.enumVal "P_UNPACK")
                        (.ret
                          (.call b callWordBoundary [(.load m), (.load r), (.load kind), (.load dst)]))))))),
              (.label
                (.enumVal "P_ADD")
                (.label
                  (.enumVal "P_SUB")
                  (.label
                    (.enumVal "P_NUMEQUAL")
                    (.label
                      (.enumVal "P_LT")
                      (.label
                        (.enumVal "P_MUL")
                        (.ret
                          (.call b callArithmetic [(.load m), (.load r), (.load kind), (.load dst)]))))))),
              (.label
                (.enumVal "P_XOR")
                (.label
                  (.enumVal "P_AND")
                  (.label
                    (.enumVal "P_OR")
                    (.label
                      (.enumVal "P_INVERT")
                      (.label
                        (.enumVal "P_BYTEREV")
                        (.ret (.call b callByteop [(.load m), (.load r), (.load kind), (.load dst)]))))))),
              (.label
                (.enumVal "P_RIPEMD160")
                (.label
                  (.enumVal "P_SHA1")
                  (.label
                    (.enumVal "P_HASH256")
                    (.label
                      (.enumVal "P_HASH160")
                      (.ret
                        (.convert .truth b
                          (.op "&&" i
                            (.convert .integral i
                              (.call b callRsOperand
                                [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                            (.convert .integral i
                              (.call b callRsPolicyHash
                                [(.load m), (.load kind), (.load a), (.load dst)]))))))))),
              (.label
                (.enumVal "P_EQUAL")
                (.branch
                  (.op "||" i
                    (.unary "!" i
                      (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                    (.unary "!" i
                      (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" vB)])))
                  (.ret (.convert .truth b .no))
                  .absent)),
              (.branch
                (.unary "!" i
                  (.call b callDebit
                    [
                      (.load m),
                      (.call sz callUnits
                        [
                          (.cond sz
                            (.op ">" i (.load (.dot "len" sz a)) (.load (.dot "len" sz vB)))
                            (.load (.dot "len" sz a))
                            (.load (.dot "len" sz vB))),
                          (.convert .integral sz (.num 8 i))])]))
                (.ret (.convert .truth b .no))
                .absent),
              (.ret
                (.call b callPutBool
                  [
                    (.load m),
                    (.load dst),
                    (.convert .truth b
                      (.op "&&" i
                        (.op "==" i (.load (.dot "len" sz a)) (.load (.dot "len" sz vB)))
                        (.group
                          (.op "||" i
                            (.unary "!" i (.load (.dot "len" sz a)))
                            (.unary "!" i
                              (.call i callMemcmp
                                [
                                  (.convert .bit "const void *"
                                    (.load (.dot "data" "const uint8_t *" a))),
                                  (.convert .bit "const void *"
                                    (.load (.dot "data" "const uint8_t *" vB))),
                                  (.load (.dot "len" sz a))]))))))])),
              (.label
                (.enumVal "P_BOOLAND")
                (.label
                  (.enumVal "P_BOOLOR")
                  (.branch
                    (.op "||" i
                      (.op "||" i
                        (.unary "!" i
                          (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                        (.unary "!" i
                          (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" vB)])))
                      (.unary "!" i
                        (.call b callDebit
                          [
                            (.load m),
                            (.call sz callUnits
                              [
                                (.op "+" sz (.load (.dot "len" sz a)) (.load (.dot "len" sz vB))),
                                (.convert .integral sz (.num 8 i))])])))
                    (.ret (.convert .truth b .no))
                    .absent))),
              (.eval
                (.op "=" b value
                  (.convert .truth b
                    (.cond i
                      (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_BOOLAND")))
                      (.op "&&" i
                        (.convert .integral i (test a))
                        (.convert .integral i (test vB)))
                      (.op "||" i
                        (.convert .integral i (test a))
                        (.convert .integral i (test vB))))))),
              (.ret (.call b callPutBool [(.load m), (.load dst), (.load value)])),
              (.label
                (.enumVal "P_TRUTH")
                (.label
                  (.enumVal "P_NOT")
                  (.label
                    (.enumVal "P_VERIFY")
                    (.branch
                      (.op "||" i
                        (.unary "!" i
                          (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                        (.unary "!" i
                          (.call b callDebit
                            [
                              (.load m),
                              (.call sz callUnits
                                [(.load (.dot "len" sz a)), (.convert .integral sz (.num 8 i))])])))
                      (.ret (.convert .truth b .no))
                      .absent)))),
              (.eval (.op "=" b value (test a))),
              (.branch
                (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_VERIFY")))
                (.ret (.load value))
                .absent),
              (.ret
                (.call b callPutBool
                  [
                    (.load m),
                    (.load dst),
                    (.convert .truth b
                      (.cond i
                        (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_NOT")))
                        (.unary "!" i (.load value))
                        (.convert .integral i (.load value))))])),
              (.label
                (.enumVal "P_SIZE")
                (.branch (.op "&&" i
                  (.op "&&" i deques (.op "<" i (.load position) (.load (.dot "len" sz inputBytes))))
                  (.op "==" i (.convert .integral i (.convert .unqual w8
                    (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" inputBytes))
                      (.load position)))) (.hex 0x0f i)))
                  (.block [.eval (.unary "++" sz position),
                    .ret (.call b callWriteWord [.load m, .load dst,
                      .convert .integral w64 (.load (.arrow "program_length" sz (.load m)))])])
                  .absent)),
              (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.convert .integral i
                        (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                      (.convert .integral i
                        (.call b callWriteWord
                          [(.load m), (.load dst), (.convert .integral w64 (.load (.dot "len" sz a)))]))))),
              (.label
                (.enumVal "P_MOVE")
                (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.op "&&" i
                        (.convert .integral i
                          (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                        (.convert .integral i
                          (.call b callDebit
                            [
                              (.load m),
                              (.call sz callUnits
                                [(.load (.dot "len" sz a)), (.convert .integral sz (.num 8 i))])])))
                      (.convert .integral i
                        (.call b callRsWriteValue [(.load m), (.load dst), (.load a)])))))),
              (.label
                (.enumVal "P_DEPTH")
                (.branch
                  (.load (.arrow "deques" "Deques *" (.load m)))
                  (.ret (.convert .truth b .no))
                  .absent)),
              (.ret
                (.call b callWriteWord
                  [
                    (.load m),
                    (.load dst),
                    (.convert .integral w64 (.load (.arrow "main_count" w16 (.load m))))])),
              (.label
                (.enumVal "P_PEEK")
                (.label
                  (.enumVal "P_TAKE")
                  (.branch
                    (.op "||" i
                      (.unary "!" i
                        (.call b callNumericOperand
                          [(.load m), (.load r), (.unary "&" "uint64_t *" n)]))
                      (.op ">" i (.load n) (.convert .integral w64 (.maxVal 0))))
                    (.ret (.convert .truth b .no))
                    .absent))),
              (.ret
                (.convert .truth b
                  (.op "&&" i
                    (.convert .integral i
                      (.call b callRsStackAt
                        [
                          (.load m),
                          (.cast .integral sz (.load n)),
                          (.convert .truth b
                            (.op "==" i (.load kind) (.convert .integral u (.enumVal "P_TAKE")))),
                          (.unary "&" "RsSpan *" vB)]))
                    (.convert .integral i
                      (.call b callRsWriteValue [(.load m), (.load dst), (.load vB)]))))),
              (.label
                (.enumVal "P_TOALT")
                (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.op "&&" i
                        (.convert .integral i
                          (.call b callRsOperand [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                        (.convert .integral i
                          (.call b callDebit
                            [
                              (.load m),
                              (.call sz callUnits
                                [(.load (.dot "len" sz a)), (.convert .integral sz (.num 8 i))])])))
                      (.convert .integral i (.call b callRsAltPush [(.load m), (.load a)])))))),
              (.label
                (.enumVal "P_FROMALT")
                (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.op "&&" i
                        (.convert .integral i
                          (.call b callRsAltPop [(.load m), (.unary "&" "RsSpan *" a)]))
                        (.convert .integral i
                          (.call b callDebit
                            [
                              (.load m),
                              (.call sz callUnits
                                [(.load (.dot "len" sz a)), (.convert .integral sz (.num 8 i))])])))
                      (.convert .integral i
                        (.call b callRsWriteValue [(.load m), (.load dst), (.load a)])))))),
              (.label
                (.enumVal "P_ABS_HEIGHT")
                (.label
                  (.enumVal "P_ABS_TIME")
                  (.label
                    (.enumVal "P_REL_BLOCKS")
                    (.label
                      (.enumVal "P_REL_TIME512")
                      (.ret
                        (.convert .truth b
                          (.op "&&" i
                            (.convert .integral i
                              (.call b callRsOperand
                                [(.load m), (.load r), (.unary "&" "RsSpan *" a)]))
                            (.convert .integral i
                              (.call b callTimelock
                                [
                                  (.load (.arrow "v" "const RsVerifier *" (.load m))),
                                  (.load kind),
                                  (.load a)]))))))))),
              (.label
                (.enumVal "P_RES1")
                (.label
                  (.enumVal "P_RES2")
                  (.ret
                    (.call b callRsTake
                      [(.load r), (.convert .integral sz (.num 1 i)), (.unary "&" "RsSpan *" a)])))),
              (.label (.enumVal "P_LOADCURVE") (.ret (.call b callLoadCurve [(.load m), (.load r)]))),
              (.label
                (.enumVal "P_BIP340SCHNORR")
                (.ret (.call b callSchnorr [(.load m), (.load r), (.load dst)]))),
              (.fallback (.ret (.convert .truth b .no)))]))])⟩

def accumulate : Program :=
  let product : Expr := .param "product" "RsProduct"
  let low : Expr := .dot "low" w64 product
  let high : Expr := .dot "high" w64 product
  let add := fun name =>
    let value : Expr := .load (.param name w64)
    [Stmt.eval (.update "+=" w64 w64 low value),
     Stmt.eval (.update "+=" w64 w64 high
       (.convert .integral w64 (.op "<" i (.load low) value)))]
  ⟨"rs_accumulate", "RsProduct", "static inline ",
    [.named "product" "RsProduct", .named "c" w64, .named "d" w64],
    .block (add "c" ++ add "d" ++ [.ret (.load product)])⟩

def packedProduct : Program :=
  let m : Expr := .load (.param "m" "Machine *")
  let r : Expr := .load (.param "r" "Reader *")
  let op : Expr := .load (.param "op" u)
  let high : Expr := .var "high" w8
  let acc : Expr := .load (.var "accumulate" b)
  let product : Expr := .var "product" "RsProduct"
  let word := fun name => Expr.load (.var name w64)
  let missing := fun name => Expr.unary "!" i (.call b callNumericOperand
    [m, r, .unary "&" "uint64_t *" (.var name w64)])
  let failIf := fun test => Stmt.branch test (.ret (.convert .truth b .no)) .absent
  let write := fun dst field => Expr.convert .integral i (.call b callWriteWord
    [m, dst, .load (.dot field w64 product)])
  let callAcc : Expr := .convert .function "RsProduct (*)(RsProduct, uint64_t, uint64_t)"
    (.fn "rs_accumulate" "RsProduct (RsProduct, uint64_t, uint64_t)")
  ⟨"rs_packed_product", b, "",
    [.named "m" "Machine *", .named "r" "Reader *", .named "op" u, .named "dst" u],
    .block [
      .declare [.initialized "high" w8 (.convert .integral w8
        (.op "&" u op (.convert .integral u (.num 15 i))))],
      .declare [.named "a" w64, .named "b" w64, .named "c" w64, .named "d" w64],
      .declare [.initialized "accumulate" b (.convert .truth b
        (.op "==" i op (.convert .integral u (.num 12 i))))],
      failIf (.op "&&" i (.convert .integral i acc) (.group (.op "||" i
        (.unary "!" i (.call b callRsByte [r, .unary "&" "uint8_t *" high]))
        (.op ">" i (.convert .integral i (.load high)) (.num 15 i))))),
      failIf (.op "||" i (.op "||" i
        (.unary "!" i (.call b callDebit [m, .convert .integral sz
          (.cond i (.convert .integral i acc) (.num 2 i) (.num 1 i))]))
        (missing "a")) (missing "b")),
      .declare [.initialized "product" "RsProduct" (.init "RsProduct"
        [.op "*" w64 (word "a") (word "b"), .call w64 callProductHigh [word "a", word "b"]])],
      .branch acc (.block [
        failIf (.op "||" i (missing "c") (missing "d")),
        .eval (.op "=" "RsProduct" product
          (.call "RsProduct" callAcc [.load product, word "c", word "d"]))]) .absent,
      .ret (.convert .truth b (.op "&&" i
        (write (.convert .integral u (.load high)) "high")
        (write (.load (.param "dst" u)) "low"))) ]⟩

def headerPrograms := [accumulate]

def programs := [
  scriptNumber,
  encodeScriptNumber,
  putBool,
  readUnsigned,
  encodeUnsigned,
  writeWord,
  wordBoundary,
  productHigh,
  numericOperand,
  arithmetic,
  truth,
  byteop,
  loadCurve,
  schnorr,
  timelock,
  rsPolicyOp,
  packedProduct]

end RegScript.RestrictedC.Verifier.Policy
