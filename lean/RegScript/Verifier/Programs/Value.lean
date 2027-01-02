import RegScript.Verifier.Programs.Reader
import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Value

private def callDebit : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
private def callDigits : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "digits" "_Bool (Machine *, Reader *, unsigned int)"))
private def callField : Expr :=
  (.convert .function "uint8_t (*)(RsSpan, size_t, unsigned int)"
    (.fn "field" "uint8_t (RsSpan, size_t, unsigned int)"))
private def callJoin : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "join" "_Bool (Machine *, Reader *, unsigned int)"))
private def callJoinBits : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "join_bits" "_Bool (Machine *, Reader *, unsigned int)"))
private def callMemcmp : Expr :=
  (.convert .function "int (*)(const void *, const void *, unsigned long)"
    (.fn "memcmp" "int (const void *, const void *, unsigned long)"))
private def callMemcpy : Expr :=
  (.convert .function "void *(*)(void *, const void *, unsigned long)"
    (.fn "memcpy" "void *(void *, const void *, unsigned long)"))
private def callMemset : Expr :=
  (.convert .function "void *(*)(void *, int, unsigned long)"
    (.fn "memset" "void *(void *, int, unsigned long)"))
private def callReadUint : Expr :=
  (.convert .function "uint64_t (*)(RsSpan)" (.fn "read_uint" "uint64_t (RsSpan)"))
private def callRsByte : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
private def callRsHashOp : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "rs_hash_op" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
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
private def callSighash : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "sighash" "_Bool (Machine *, Reader *, unsigned int)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))
private def callVerifyEqual : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "verify_equal" "_Bool (Machine *, Reader *, unsigned int)"))
private def callWriteUint : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, uint64_t, unsigned int, _Bool)"
    (.fn "write_uint" "_Bool (Machine *, unsigned int, uint64_t, unsigned int, _Bool)"))

structure FieldSpec where
  available : Nat
  modulus : Nat
  divisor : Nat
  next : Nat
  remaining : Nat

def FieldSpec.handler (spec : FieldSpec) : Program :=
  let bit : Expr := (.param "bit" sz)
  let data : Expr := (.param "data" "RsSpan")
  let width : Expr := (.param "width" u)
  let avail : Expr := (.var "avail" u)
  let value : Expr := (.var "value" u)
  let extra : Expr := (.var "extra" u)
  ⟨"field", w8, "static ", [(.named "data" "RsSpan"), (.named "bit" sz), (.named "width" u)],
    (.block
      [
        (.declare
          [
            (.initialized "avail" u
              (.convert .integral u
                (.op "-" sz
                  (.convert .integral sz (.num spec.available i))
                  (.op "%" sz (.load bit) (.convert .integral sz (.num spec.modulus i))))))]),
        (.declare
          [
            (.initialized "value" u
              (.convert .integral u
                (.convert .unqual w8
                  (.index "const uint8_t"
                    (.load (.dot "data" "const uint8_t *" data))
                    (.op "/" sz (.load bit) (.convert .integral sz (.num spec.divisor i)))))))]),
        (.branch
          (.op "<=" i (.load width) (.load avail))
          (.eval (.update ">>=" u u value (.op "-" u (.load avail) (.load width))))
          (.block
            [
              (.declare [(.initialized "extra" u (.op "-" u (.load width) (.load avail)))]),
              (.eval
                (.op "=" u value
                  (.op "|" u
                    (.group (.op "<<" u (.load value) (.load extra)))
                    (.convert .integral u
                      (.group
                        (.op ">>" i
                          (.convert .integral i
                            (.convert .unqual w8
                              (.index "const uint8_t"
                                (.load (.dot "data" "const uint8_t *" data))
                                (.op "+" sz
                                  (.op "/" sz (.load bit) (.convert .integral sz (.num spec.divisor i)))
                                  (.convert .integral sz (.num spec.next i))))))
                          (.group (.op "-" u (.convert .integral u (.num spec.remaining i)) (.load extra)))))))))])),
        (.ret
          (.cast .integral w8
            (.group
              (.op "&" u
                (.load value)
                (.group
                  (.op "-" u
                    (.group (.op "<<" u (.num 1 u) (.load width)))
                    (.convert .integral u (.num 1 i))))))))])⟩

def field : Program := FieldSpec.handler {
  available := 8, modulus := 8, divisor := 8, next := 1, remaining := 8 }

structure DigitsSpec where
  bits : Nat

def DigitsSpec.handler (spec : DigitsSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let value : Expr := (.var "value" "RsSpan")
  let offset : Expr := (.var "offset" w8)
  let width : Expr := (.var "width" w8)
  let count : Expr := (.var "count" w8)
  let vI : Expr := (.var "i" u)
  let result : Expr := (.var "result" "uint8_t[64]")
  let dst : Expr := (.param "dst" u)
  let hi := Expr.var "hi" w8
  let lo := Expr.var "lo" w8
  let high := Expr.convert .integral i (.load hi)
  let low := Expr.convert .integral i (.load lo)
  ⟨"digits", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "value" "RsSpan")]),
        (.declare
          [
            (.named "offset" w8),
            (.named "width" w8),
            (.named "count" w8),
            (.mk "result" "uint8_t[64]" none (some "64") false)]),
        .declare [.named "hi" w8, .named "lo" w8],
        (.branch
          (.op "||" i
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" hi)]))
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" lo)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "&&" i
            (.op ">=" i (.convert .integral i (.load hi)) (.hex 0x62 i))
            (.op "<=" i (.convert .integral i (.load hi)) (.hex 0x7f i)))
          (.block
            [
              (.eval (.update "-=" w8 i hi (.hex 0x62 i))),
              (.eval (.op "=" w8 offset (.convert .integral w8 (.num 0 i))))])
          (.branch
            (.op "||" i
              (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" offset)]))
              (.group
                (.op "&&" i
                  (.op "<" i (.convert .integral i (.load hi)) (.num 30 i))
                  (.unary "!" i (.load offset)))))
            (.ret (.convert .truth b .no))
            .absent)),
        (.branch
          (.unary "!" i
            (.call b callRsSource
              [
                (.load m),
                (.convert .integral w8 (.op ">>" i (.convert .integral i (.load hi)) (.num 1 i))),
                (.unary "&" "RsSpan *" value)]))
          (.ret (.convert .truth b .no))
          .absent),
        .eval (.op "=" w8 count (.convert .integral w8 (.op "+" i
          (.group (.op "|" i (.group (.op "<<" i (.group (.op "&" i high (.num 1 i))) (.num 5 i)))
            (.group (.op ">>" i low (.num 3 i))))) (.num 1 i)))),
        .eval (.op "=" w8 width (.convert .integral w8
          (.op "+" i (.group (.op "&" i low (.num 7 i))) (.num 1 i)))),
        (.branch
          (.op "||" i
              (.op ">" i
                (.op "+" sz
                  (.convert .integral sz (.load offset))
                  (.op "*" sz
                    (.cast .integral sz (.load width))
                    (.convert .integral sz (.load count))))
                (.op "*" sz (.convert .integral sz (.num spec.bits i)) (.load (.dot "len" sz value))))
            (.unary "!" i (.call b callDebit [(.load m), (.convert .integral sz (.load count))])))
          (.ret (.convert .truth b .no))
          .absent),
        (.forLoop
          (.declare [(.initialized "i" u (.convert .integral u (.num 0 i)))])
          (.op "<" i (.load vI) (.convert .integral u (.load count)))
          (.unary "++" u vI)
          (.eval
            (.op "=" w8
              (.index w8 (.convert .array "uint8_t *" result) (.load vI))
              (.call w8 callField
                [
                  (.load value),
                  (.convert .integral sz
                    (.op "+" u
                      (.convert .integral u (.load offset))
                      (.op "*" u (.load vI) (.convert .integral u (.load width))))),
                  (.convert .integral u (.load width))])))),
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
                      (.convert .integral sz (.load count))])))]))])⟩

def digits : Program := DigitsSpec.handler {
  bits := 8 }

structure WriteSpec where
  shift : Fin 64
  remainder : UInt64

def WriteSpec.handler (spec : WriteSpec) : Program :=
  let width : Expr := (.param "width" u)
  let vOut : Expr := (.var "out" "uint8_t[8]")
  let vI : Expr := (.var "i" u)
  let value : Expr := (.param "value" w64)
  let m : Expr := (.param "m" "Machine *")
  let dst : Expr := (.param "dst" u)
  ⟨"write_uint", b, "static ", [(.named "m" "Machine *"), (.named "dst" u), (.named "value" w64),
      (.named "width" u), (.named "little" b)],
    (.block
      [
        (.declare [(.mk "out" "uint8_t[8]" none (some "8") false)]),
        (.branch
          (.op "||" i
            (.unary "!" i (.load width))
            (.op ">" i (.convert .integral "unsigned long" (.load width)) (.sizeOfExpr (.group vOut))))
          (.ret (.convert .truth b .no))
          .absent),
        (.forLoop
          (.declare [(.initialized "i" u (.load width))])
          (.op ">" i (.load vI) (.convert .integral u (.num 0 i)))
          (.unary "--" u vI)
          (.block
            [
              (.eval
                (.op "=" w8
                  (.index w8
                    (.convert .array "uint8_t *" vOut)
                    (.cond u (.convert .integral i (.load (.param "little" b)))
                      (.op "-" u (.load width) (.load vI))
                      (.op "-" u (.load vI) (.convert .integral u (.num 1 i)))))
                  (.cast .integral w8 (.load value)))),
              (.eval (.update ">>=" w64 w64 value (.num spec.shift.val i)))])),
        (.ret
          (.convert .truth b
            (.op "&&" i
              (.op "==" i (.load value) (.convert .integral w64 (.num spec.remainder.toNat i)))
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
                            (.convert .integral sz (.load width))])))])))))])⟩

def writeUint : Program := WriteSpec.handler {shift := 8, remainder := 0}

structure ReadSpec where
  seed : UInt64
  shift : Fin 64

def ReadSpec.handler (spec : ReadSpec) : Program :=
  let vI : Expr := (.var "i" sz)
  let bytes : Expr := (.param "bytes" "RsSpan")
  let value : Expr := (.var "value" w64)
  ⟨"read_uint", w64, "static ", [(.named "bytes" "RsSpan")],
    (.block
      [
        (.declare [(.initialized "value" w64 (.convert .integral w64 (.num spec.seed.toNat i)))]),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load (.dot "len" sz bytes)))
          (.unary "++" sz vI)
          (.eval
            (.op "=" w64 value
              (.op "|" w64
                (.group (.op "<<" w64 (.load value) (.num spec.shift.val i)))
                (.convert .integral w64
                  (.convert .unqual w8
                    (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" bytes)) (.load vI)))))))),
        (.ret (.load value))])⟩

def readUint : Program := ReadSpec.handler {seed := 0, shift := 8}

structure JoinBitsSpec where
  high : Nat
  low : Nat
  limit : Nat
  full : Nat
  empty : UInt64

def JoinBitsSpec.handler (spec : JoinBitsSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let high : Expr := (.var "high" "RsSpan")
  let low : Expr := (.var "low" "RsSpan")
  let shift : Expr := (.var "shift" w8)
  let width : Expr := (.var "width" u)
  let a : Expr := (.var "a" w64)
  let dst : Expr := (.param "dst" u)
  let vB : Expr := (.var "b" w64)
  ⟨"join_bits", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "high" "RsSpan"), (.named "low" "RsSpan")]),
        (.declare [(.named "x" w8), (.named "y" w8), (.named "shift" w8)]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" (.var "x" w8))]))
              (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" (.var "y" w8))])))
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" shift)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "width" u
              (.convert .integral u
                (.op "+" i
                  (.op "+" i
                    (.op "+" i (.num 1 i)
                      (.group (.op ">>" i (.convert .integral i (.load (.var "x" w8))) (.num 7 i))))
                    (.group
                      (.op "<<" i
                        (.op ">>" i (.convert .integral i (.load (.var "y" w8))) (.num 7 i))
                        (.num 1 i))))
                  (.group
                    (.op "<<" i (.op ">>" i (.convert .integral i (.load shift)) (.num 7 i)) (.num 2 i))))))]),
        (.eval (.update "&=" w8 i shift (.num 127 i))),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op "||" i
                (.op "||" i
                  (.op ">" i (.convert .integral i (.load shift)) (.num spec.limit i))
                  (.unary "!" i
                    (.call b callRsSource
                      [
                        (.load m),
                        (.convert .integral w8
                          (.op "&" i (.convert .integral i (.load (.var "x" w8))) (.num 127 i))),
                        (.unary "&" "RsSpan *" high)])))
                (.unary "!" i
                  (.call b callRsSource
                    [
                      (.load m),
                      (.convert .integral w8
                        (.op "&" i (.convert .integral i (.load (.var "y" w8))) (.num 127 i))),
                      (.unary "&" "RsSpan *" low)])))
              (.op ">" i (.load (.dot "len" sz high)) (.convert .integral sz (.num spec.high i))))
            (.op ">" i (.load (.dot "len" sz low)) (.convert .integral sz (.num spec.low i))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "a" w64 (.call w64 callReadUint [(.load high)])),
            (.initialized "b" w64 (.call w64 callReadUint [(.load low)]))]),
        (.branch
          (.op "==" i (.convert .integral i (.load shift)) (.num spec.full i))
          (.ret
            (.convert .truth b
              (.op "&&" i
                (.op "==" i (.load a) (.convert .integral w64 (.num spec.empty.toNat i)))
                (.convert .integral i
                  (.call b callWriteUint
                    [(.load m), (.load dst), (.load vB), (.load width),
                     (.convert .truth b .no)])))))
          .absent),
        (.branch
          (.op "||" i
            (.op ">>" w64 (.load vB) (.convert .integral i (.load shift)))
            (.op ">" i
              (.load a)
              (.group
                (.op ">>" "unsigned long long" (.maxVal 64) (.convert .integral i (.load shift))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.ret
          (.call b callWriteUint
            [
              (.load m),
              (.load dst),
              (.op "|" w64
                (.group (.op "<<" w64 (.load a) (.convert .integral i (.load shift))))
                (.load vB)),
              (.load width), (.convert .truth b .no)]))])⟩

def joinBits : Program := JoinBitsSpec.handler {
  high := 8, low := 8, limit := 64, full := 64, empty := 0 }

structure JoinSpec where
  initial : Nat
  start : Nat
  divisor : Nat

def JoinSpec.handler (spec : JoinSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let parts : Expr := (.var "parts" "RsSpan[64]")
  let count : Expr := (.var "count" sz)
  let vI : Expr := (.var "i" sz)
  let total : Expr := (.var "total" sz)
  let vOut : Expr := (.var "out" "uint8_t[520]")
  let offset : Expr := (.var "offset" sz)
  let dst : Expr := (.param "dst" u)
  ⟨"join", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare [(.mk "parts" "RsSpan[64]" none (some "64") false)]),
        (.declare [(.mk "out" "uint8_t[520]" none (some "520") false)]),
        (.declare [(.named "count" sz), (.initialized "total" sz (.convert .integral sz (.num spec.initial i)))]),
        (.branch
          (.unary "!" i
            (.call b callRsSegments
              [
                (.load m),
                (.load r),
                (.convert .array "RsSpan *" parts),
                (.unary "&" "size_t *" count)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load count))
          (.unary "++" sz vI)
          (.eval
            (.update "+=" sz sz total
              (.load (.dot "len" sz (.index "RsSpan" (.convert .array "RsSpan *" parts) (.load vI))))))),
        (.branch
          (.op "||" i
            (.op ">" i (.load total) (.sizeOfExpr (.group vOut)))
            (.unary "!" i
              (.call b callDebit
                [(.load m), (.call sz callUnits [(.load total), (.convert .integral sz (.num spec.divisor i))])])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.initialized "offset" sz (.convert .integral sz (.num spec.start i)))]),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load count))
          (.unary "++" sz vI)
          (.block
            [
              (.branch
                (.load
                  (.dot "len" sz (.index "RsSpan" (.convert .array "RsSpan *" parts) (.load vI))))
                (.eval
                  (.call "void *" callMemcpy
                    [
                      (.convert .bit "void *"
                        (.op "+" "uint8_t *" (.convert .array "uint8_t *" vOut) (.load offset))),
                      (.convert .bit "const void *"
                        (.load
                          (.dot "data" "const uint8_t *"
                            (.index "RsSpan" (.convert .array "RsSpan *" parts) (.load vI))))),
                      (.load
                        (.dot "len" sz
                          (.index "RsSpan" (.convert .array "RsSpan *" parts) (.load vI))))]))
                .absent),
              (.eval
                (.update "+=" sz sz offset
                  (.load
                    (.dot "len" sz (.index "RsSpan" (.convert .array "RsSpan *" parts) (.load vI))))))])),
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
                      (.load total)])))]))])⟩

def join : Program := JoinSpec.handler {initial := 0, start := 0, divisor := 8}

inductive SpanSide where
  | left | right

def SpanSide.length : SpanSide → Expr
  | .left => .load (.dot "len" sz (.var "left" "RsSpan"))
  | .right => .load (.dot "len" sz (.var "right" "RsSpan"))

/-- Preserve both operands of the test and both branches of the
size expression. Swapping the test and the results can leave the
computed charge unchanged while changing the source. -/
structure LengthChoice where
  lhs : SpanSide
  rhs : SpanSide
  greater : SpanSide
  otherwise : SpanSide

def LengthChoice.expr (x : LengthChoice) : Expr :=
  .cond sz (.op ">" i x.lhs.length x.rhs.length) x.greater.length x.otherwise.length

structure VerifyEqualSpec where
  width : Nat
  measure : LengthChoice

def VerifyEqualSpec.handler (spec : VerifyEqualSpec) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let dst : Expr := (.param "dst" u)
  let left : Expr := (.var "left" "RsSpan")
  let r : Expr := (.param "r" "Reader *")
  let selector : Expr := (.var "selector" w8)
  let right : Expr := (.var "right" "RsSpan")
  ⟨"verify_equal", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "selector" w8)]),
        (.declare [(.named "left" "RsSpan"), (.named "right" "RsSpan")]),
        (.branch
          (.unary "!" i (.call b callRsSource
            [.load m, .cast .integral w8 (.load dst), .unary "&" "RsSpan *" left]))
          (.ret (.convert .truth b .no)) .absent),
        .branch (.unary "!" i (.call b
          (.convert .function "_Bool (*)(Reader *, uint8_t *, RsSpan *)"
            (.fn "rs_equality_field" "_Bool (Reader *, uint8_t *, RsSpan *)"))
          [.load r, .unary "&" "uint8_t *" selector, .unary "&" "RsSpan *" right]))
          (.ret (.convert .truth b .no)) .absent,
        .branch (.op "&&" i (.op "<" i (.convert .integral i (.load selector)) (.num 128 i))
          (.unary "!" i (.call b callRsSource
            [.load m, .load selector, .unary "&" "RsSpan *" right])))
          (.ret (.convert .truth b .no)) .absent,
        (.ret
          (.convert .truth b
            (.op "&&" i
              (.op "&&" i
                (.convert .integral i
                  (.call b callDebit
                    [
                      (.load m),
                      (.call sz callUnits
                        [
                          spec.measure.expr,
                          (.convert .integral sz (.num spec.width i))])]))
                (.op "==" i (.load (.dot "len" sz left)) (.load (.dot "len" sz right))))
              (.group
                (.op "||" i
                  (.unary "!" i (.load (.dot "len" sz left)))
                  (.unary "!" i
                    (.call i callMemcmp
                      [
                        (.convert .bit "const void *" (.load (.dot "data" "const uint8_t *" left))),
                        (.convert .bit "const void *" (.load (.dot "data" "const uint8_t *" right))),
                        (.load (.dot "len" sz left))])))))))])⟩

def verifyEqual : Program := VerifyEqualSpec.handler {
  width := 8
  measure := {lhs := .left, rhs := .right, greater := .left, otherwise := .right} }

structure SighashSpec where
  cost : Nat
  smallLast : Nat
  largeFirst : Nat
  largeLast : Nat
  bias : Nat
  width : Nat

def SighashSpec.handler (spec : SighashSpec) : Program :=
  let r : Expr := (.param "r" "Reader *")
  let operand : Expr := .var "operand" w8
  let value : Expr := .var "value" "RsSpan"
  let position : Expr := .var "position" w32
  let flag : Expr := (.var "flag" w8)
  let m : Expr := (.param "m" "Machine *")
  let index : Expr := (.var "index" u)
  let dst : Expr := (.param "dst" u)
  ⟨"sighash", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "operand" w8)]),
        (.branch
          (.op "||" i
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" operand)]))
            (.unary "!" i (.call b callDebit [(.load m), (.convert .integral sz (.num spec.cost i))])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "flag" w8
              (.convert .integral w8
                (.op "|" i
                  (.group (.op "&" i (.convert .integral i (.load operand)) (.num 3 i)))
                  (.op "<<" i
                    (.group (.op "&" i (.convert .integral i (.load operand)) (.num 4 i)))
                    (.num 5 i)))))]),
        (.declare
          [
            (.initialized "positioned" b
              (.convert .truth b
                (.cond i
                  (.op "<" i (.convert .integral i (.load operand)) (.num 16 i))
                  (.op "!=" i
                    (.group (.op "&" i (.convert .integral i (.load operand)) (.num 8 i)))
                    (.num 0 i))
                  (.op ">=" i (.convert .integral i (.load operand)) (.num 32 i)))))]),
        (.branch
          (.op ">=" i (.convert .integral i (.load operand)) (.num 16 i))
          (.block
            [
              (.declare [(.named "value" "RsSpan")]),
              (.branch
                (.op "||" i
                  (.unary "!" i
                    (.call b callRsSource
                      [
                        (.load m),
                        (.convert .integral w8
                          (.op "&" i (.convert .integral i (.load operand)) (.num 15 i))),
                        (.unary "&" "RsSpan *" value)]))
                  (.op "!=" i (.load (.dot "len" sz value)) (.convert .integral sz (.num 1 i))))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.op "=" w8 flag
                  (.convert .unqual w8
                    (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" value)) (.num 0 i)))))])
          .absent),
        (.declare [(.named "index" u)]),
        (.branch
          (.op "<=" i (.convert .integral i (.load flag)) (.num spec.smallLast i))
          (.eval (.op "=" u index (.convert .integral u (.load flag))))
          (.branch
            (.op "&&" i
              (.op ">=" i (.convert .integral i (.load flag)) (.hex spec.largeFirst i))
              (.op "<=" i (.convert .integral i (.load flag)) (.hex spec.largeLast i)))
            (.eval
              (.op "=" u index
                (.op "+" u
                  (.op "-" u (.convert .integral u (.load flag)) (.hex spec.largeFirst u))
                  (.convert .integral u (.num spec.bias i)))))
            (.ret (.convert .truth b .no)))),
        (.declare [(.initialized "position" w32 (.maxVal 32))]),
        (.branch
          (.load (.var "positioned" b))
          (.eval (.op "=" w32 position (ProgramReader.position (.load m) (.load r)
            (.op "-" sz (.load (.arrow "pos" sz (.load r))) (.convert .integral sz (.num 2))))))
          .absent),
        (.branch (.op "!=" i (.load (.arrow "cached_position" w32 (.load m))) (.load position))
          (.block [
            (.eval (.op "=" w32 (.arrow "cached_position" w32 (.load m)) (.load position))),
            (.eval (.op "=" w8 (.arrow "cached_flags" w8 (.load m)) (.convert .integral w8 (.num 0 i))))])
          .absent),
        (.branch
          (.unary "!" i
            (.group
              (.op "&" u
                (.convert .integral u (.load (.arrow "cached_flags" w8 (.load m))))
                (.group (.op "<<" u (.num 1 u) (.load index))))))
          (.block
            [
              (.branch
                (.op "||" i
                  (.unary "!" i
                    (.convert .unqual "_Bool (*)(void *, uint8_t, uint32_t, uint8_t *)"
                      (.arrow "sighash" "_Bool (*const)(void *, uint8_t, uint32_t, uint8_t *)"
                        (.load (.arrow "v" "const RsVerifier *" (.load m))))))
                  (.unary "!" i
                    (.call b
                      (.convert .unqual "_Bool (*)(void *, uint8_t, uint32_t, uint8_t *)"
                        (.arrow "sighash" "_Bool (*const)(void *, uint8_t, uint32_t, uint8_t *)"
                          (.load (.arrow "v" "const RsVerifier *" (.load m)))))
                      [
                        (.convert .unqual "void *"
                          (.arrow "user" "void *const"
                            (.load (.arrow "v" "const RsVerifier *" (.load m))))),
                        (.load flag),
                        (.load position),
                        (.convert .array "uint8_t *"
                          (.index "uint8_t[32]"
                            (.convert .array "uint8_t (*)[32]"
                              (.arrow "digests" "uint8_t[7][32]" (.load m)))
                            (.load index)))])))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.update "|=" w8 i
                  (.arrow "cached_flags" w8 (.load m))
                  (.convert .integral i
                    (.cast .integral w8 (.group (.op "<<" u (.num 1 u) (.load index)))))))])
          .absent),
        (.ret
          (.call b callRsWriteValue
            [
              (.load m),
              (.load dst),
              (.load
                (.literal "RsSpan"
                  (.init "RsSpan"
                    [
                      (.convert .noop "const uint8_t *"
                        (.convert .array "uint8_t *"
                          (.index "uint8_t[32]"
                            (.convert .array "uint8_t (*)[32]"
                              (.arrow "digests" "uint8_t[7][32]" (.load m)))
                            (.load index)))),
                      (.convert .integral sz (.num spec.width i))])))]))])⟩

def sighash : Program := SighashSpec.handler {
  cost := 25, smallLast := 3, largeFirst := 0x81, largeLast := 0x83, bias := 4, width := 32 }

def rsBaseOp : Program :=
  let op : Expr := (.param "op" u)
  let r : Expr := (.param "r" "Reader *")
  let n : Expr := (.var "n" w8)
  let m : Expr := (.param "m" "Machine *")
  let data : Expr := (.var "data" "RsSpan")
  let dst : Expr := (.param "dst" u)
  ⟨"rs_base_op", b, "", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "op" u), (.named "dst" u)],
    (.block
      [
        (.declare [(.named "data" "RsSpan")]),
        (.declare [(.named "n" w8)]),
        (.switch
          (.load op)
          (.block
            [
              (.label
                (.enumVal "OP_READ")
                (.ret
                  (.convert .truth b
                    (.op "&&" i
                      (.op "&&" i
                        (.op "&&" i
                          (.convert .integral i
                            (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" n)]))
                          (.convert .integral i (.load n)))
                        (.convert .integral i
                          (.call b callRsTake
                            [
                              (.unary "&" "Reader *" (.arrow "stream" "Reader" (.load m))),
                              (.convert .integral sz (.load n)),
                              (.unary "&" "RsSpan *" data)])))
                      (.convert .integral i
                        (.call b callRsWriteValue [(.load m), (.load dst), (.load data)])))))),
              (.label
                (.enumVal "OP_HASH")
                (.label
                  (.enumVal "OP_PATH")
                  (.label
                    (.enumVal "OP_CHAIN")
                    (.ret (.call b callRsHashOp [(.load m), (.load r), (.load op), (.load dst)]))))),
              (.label
                (.enumVal "OP_SLICE")
                (.ret
                  (.call b
                    (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
                      (.fn "rs_packed_slice" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
                    [.load m, .load r, .convert .integral u (.enumVal "RS_SLICE_SHORT"), .load dst]))),
              (.label
                (.enumVal "OP_JOIN_BITS")
                (.ret (.call b callJoinBits [(.load m), (.load r), (.load dst)]))),
              (.label
                (.enumVal "OP_JOIN")
                (.ret (.call b callJoin [(.load m), (.load r), (.load dst)]))),
              (.label
                (.enumVal "OP_DIGITS")
                (.ret (.call b callDigits [(.load m), (.load r), (.load dst)]))),
              (.label
                (.enumVal "OP_REDUCE")
                (.ret
                  (.call b
                    (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
                      (.fn "reduce_bytes" "_Bool (Machine *, Reader *, unsigned int)"))
                    [.load m, .load r, .load dst]))),
              (.label
                (.enumVal "OP_VERIFY_EQUAL")
                (.ret (.call b callVerifyEqual [(.load m), (.load r), (.load dst)]))),
              (.label
                (.enumVal "OP_SIGHASH")
                (.ret (.call b callSighash [(.load m), (.load r), (.load dst)]))),
              (.fallback (.ret (.convert .truth b .no)))]))])⟩

private def callRsSliceFields : Expr :=
  .convert .function "_Bool (*)(Reader *, unsigned int, RsSlice *)"
    (.fn "rs_slice_fields" "_Bool (Reader *, unsigned int, RsSlice *)")

private def callRsReduce : Expr :=
  .convert .function "uint32_t (*)(unsigned int, RsSpan, const uint8_t *, uint8_t)"
    (.fn "rs_reduce" "uint32_t (unsigned int, RsSpan, const uint8_t *, uint8_t)")

def rsPackedSlice : Program :=
  let r : Expr := .param "r" "Reader *"
  let form : Expr := .param "form" u
  let spec : Expr := .var "spec" "RsSlice"
  let m : Expr := .param "m" "Machine *"
  let dst : Expr := .param "dst" u
  let value : Expr := .var "value" "RsSpan"
  let scale : Expr := .var "scale" u
  let offset : Expr := .var "offset" u
  let bits : Expr := .var "bits" u
  let result : Expr := .var "result" "uint8_t[255]"
  let pad : Expr := .var "pad" sz
  let idx : Expr := .var "i" sz
  let n : Expr := .var "n" u
  ⟨"rs_packed_slice", b, "", [.named "m" "Machine *", .named "r" "Reader *", .named "form" u, .named "dst" u],
    .block
      [
        .declare [.named "spec" "RsSlice"],
        (.declare [(.initialized "start" sz (.load (.arrow "pos" sz (.load r))))]),
        .branch
          (.op "||" i
            (.op "||" i
              (.unary "!" i
                (.call b callRsSliceFields [.load r, .load form, .unary "&" "RsSlice *" spec]))
              (.unary "!" i (.load (.dot "width" w32 spec))))
            (.op ">" i (.load (.dot "width" w32 spec))
              (.convert .integral w32 (.enumVal "RS_VALUE_BYTES"))))
          (.ret (.convert .truth b .no)) .absent,
        (.branch
          (.op "==" i (.load form) (.convert .integral u (.enumVal "RS_SLICE_SHORT")))
          (.block
            [
              (.declare
                [
                  (.initialized "tag" u
                    (.convert .integral u
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" (.load r))))
                          (.load (.var "start" sz))))))]),
              (.branch
                (.op "==" i
                  (.group (.op "&" u (.load (.var "tag" u)) (.convert .integral u (.num 15 i))))
                  (.convert .integral u (.num 15 i)))
                (.block
                  [
                    (.branch
                      (.op "&&" i
                        (.op "&&" i
                          (.op ">=" i (.load (.var "tag" u)) (.convert .integral u (.num 64 i)))
                          (.op "<" i (.load (.var "tag" u)) (.convert .integral u (.num 128 i))))
                        (.group
                          (.op "||" i
                            (.op "<" i
                              (.load (.dot "length" w32 spec))
                              (.convert .integral w32 (.num 2 i)))
                            (.op ">" i
                              (.load (.dot "length" w32 spec))
                              (.convert .integral w32 (.num 56 i))))))
                      (.ret (.convert .truth b .no))
                      .absent)])
                (.block
                  [
                    (.declare
                      [
                        (.initialized "mode" u
                          (.op "&" u (.load (.var "tag" u)) (.convert .integral u (.hex 0xf0 i))))]),
                    (.branch
                      (.op "&&" i
                        (.op "==" i (.load (.var "mode" u)) (.convert .integral u (.hex 0x30 i)))
                        (.group
                          (.op "||" i
                            (.group (.op "&&" i
                              (.op "<" i
                                (.load (.dot "start" w32 spec))
                                (.convert .integral w32 (.num 64 i)))
                              (.op "==" i
                                (.load (.dot "length" w32 spec))
                                (.convert .integral w32 (.num 1 i)))))
                            (.group
                              (.op "&&" i
                                (.op "&&" i
                                  (.unary "!" i (.load (.dot "start" w32 spec)))
                                  (.op ">=" i
                                    (.load (.dot "length" w32 spec))
                                    (.convert .integral w32 (.num 2 i))))
                                (.op "<=" i
                                  (.load (.dot "length" w32 spec))
                                  (.convert .integral w32 (.num 56 i))))))))
                      (.ret (.convert .truth b .no))
                      .absent),
                    (.branch
                      (.op "&&" i
                        (.op "&&" i
                          (.op "&&" i
                            (.group
                              (.op "||" i
                                (.op "==" i (.load (.var "mode" u)) (.convert .integral u (.num 64 i)))
                                (.op "==" i (.load (.var "mode" u)) (.convert .integral u (.num 192 i)))))
                            (.unary "!" i (.load (.dot "start" w32 spec))))
                          (.load (.dot "length" w32 spec)))
                        (.op "<=" i (.load (.dot "length" w32 spec)) (.convert .integral w32 (.num 48 i))))
                      (.ret (.convert .truth b .no))
                      .absent)]))])
          .absent),
        .branch (.load (.dot "indexed" b spec))
          (.block
            [
              .branch (.unary "!" i (.load (.arrow "in_loop" b (.load m))))
                (.ret (.convert .truth b .no)) .absent,
              .eval
                (.update "+=" w32 w32 (.dot "start" w32 spec)
                  (.op "*" w32 (.convert .integral w32 (.load (.arrow "ordinal" w8 (.load m))))
                    (.load (.dot "length" w32 spec))))]) .absent,
        .branch
          (.unary "!" i
            (.call b callDebit
              [
                .load m,
                .call sz callUnits
                  [
                    .convert .integral sz (.load (.dot "width" w32 spec)),
                    .convert .integral sz (.num 8 i)]])) (.ret (.convert .truth b .no))
          .absent,
        .branch (.load (.dot "program" b spec))
          (.block
            [
              .branch
                (.op ">" i
                  (.convert .integral sz
                    (.op "+" w32 (.load (.dot "start" w32 spec)) (.load (.dot "length" w32 spec))))
                  (.load (.arrow "program_length" sz (.load m))))
                (.ret (.convert .truth b .no)) .absent,
              .ret
                (.call b callRsWriteValue
                  [
                    .load m,
                    .load dst,
                    ProgramReader.range (.load m)
                      (.convert .integral sz (.load (.dot "start" w32 spec)))
                      (.convert .integral sz (.load (.dot "length" w32 spec)))])])
          .absent,
        .declare [.named "value" "RsSpan"],
        .branch
          (.unary "!" i
            (.call b callRsSource
              [.load m, .load (.dot "selector" w8 spec), .unary "&" "RsSpan *" value]))
          (.ret (.convert .truth b .no)) .absent,
        .declare
          [
            .initialized "scale" u
              (.convert .integral u
                (.cond i (.convert .integral i (.load (.dot "bytes" b spec))) (.num 8 i) (.num 1 i)))],
        .declare
          [
            .initialized "offset" u (.op "*" u (.load (.dot "start" w32 spec)) (.load scale)),
            .initialized "bits" u (.op "*" u (.load (.dot "length" w32 spec)) (.load scale))],
        .branch
          (.op "||" i
            (.op ">" i (.convert .integral sz (.op "+" u (.load offset) (.load bits)))
              (.op "*" sz (.convert .integral sz (.num 8 i)) (.load (.dot "len" sz value))))
            (.op ">" i (.load bits)
              (.op "*" w32 (.convert .integral w32 (.num 8 i)) (.load (.dot "width" w32 spec)))))
          (.ret (.convert .truth b .no)) .absent,
        .declare [{ name := "result", ty := "uint8_t[255]", bound := some "255" }],
        .declare
          [
            .initialized "pad" sz
              (.op "-" sz (.convert .integral sz (.load (.dot "width" w32 spec)))
                (.call sz callUnits
                  [.convert .integral sz (.load bits), .convert .integral sz (.num 8 i)]))],
        .eval
          (.call "void *" callMemset
            [.convert .bit "void *" (.convert .array "uint8_t *" result), .num 0 i, .load pad]),
        .branch (.load (.dot "bytes" b spec))
          (.block
            [
              .branch (.load (.dot "length" w32 spec))
                (.eval
                  (.call "void *" callMemcpy
                    [
                      .convert .bit "void *"
                        (.op "+" "uint8_t *" (.convert .array "uint8_t *" result) (.load pad)),
                      .convert .bit "const void *"
                        (.op "+" "const uint8_t *" (.load (.dot "data" "const uint8_t *" value))
                          (.load (.dot "start" w32 spec))),
                      .convert .integral "unsigned long" (.load (.dot "length" w32 spec))]))
                .absent])
          (.block
            [
              .forLoop (.declare [.initialized "i" sz (.load pad)])
                (.op "<" i (.load idx) (.convert .integral sz (.load (.dot "width" w32 spec))))
                (.unary "++" sz idx)
                (.block
                  [
                    .declare
                      [
                        .initialized "n" u
                          (.cond u (.op "%" u (.load bits) (.convert .integral u (.num 8 i)))
                            (.op "%" u (.load bits) (.convert .integral u (.num 8 i)))
                            (.convert .integral u (.num 8 i)))],
                    .eval
                      (.op "=" w8 (.index w8 (.convert .array "uint8_t *" result) (.load idx))
                        (.call w8 callField
                          [.load value, .convert .integral sz (.load offset), .load n])),
                    .eval (.update "+=" u u offset (.load n)),
                    .eval (.update "-=" u u bits (.load n))])]),
        .ret
          (.call b callRsWriteValue
            [
              .load m,
              .load dst,
              .load
                (.literal "RsSpan"
                  (.init "RsSpan"
                    [
                      .convert .noop "const uint8_t *" (.convert .array "uint8_t *" result),
                      .convert .integral sz (.load (.dot "width" w32 spec))]))])]⟩

def reduceBytes : Program :=
  let m : Expr := .param "m" "Machine *"
  let r : Expr := .param "r" "Reader *"
  let left : Expr := .var "left" "RsSpan"
  let source : Expr := .var "source" w8
  let flags : Expr := .var "flags" w8
  let right : Expr := .var "right" "RsSpan"
  let mode : Expr := .var "mode" u
  let dst : Expr := .param "dst" u
  ⟨"reduce_bytes", b, "static ", [.named "m" "Machine *", .named "r" "Reader *", .named "dst" u],
    .block
      [
        .declare
          [
            .named "left" "RsSpan",
            .initialized "right" "RsSpan"
              (.init "RsSpan" [.convert .nullPtr "const uint8_t *" (.num 0 i), .zero sz])],
        (.declare [(.named "lhs" w8), (.named "source" w8), (.named "flags" w8)]),
        (.branch
          (.op "||" i
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" (.var "lhs" w8))]))
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" source)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "&" i (.convert .integral i (.load (.var "lhs" w8))) (.num 128 i))
          (.block
            [
              (.eval
                (.op "=" w8 flags
                  (.convert .integral w8 (.op "&" i (.convert .integral i (.load source)) (.num 7 i))))),
              (.eval (.update ">>=" w8 i source (.num 3 i)))])
          (.branch
            (.op "||" i
              (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" flags)]))
              (.group
                (.op "&&" i
                  (.op "<" i (.convert .integral i (.load flags)) (.num 8 i))
                  (.op "<" i (.convert .integral i (.load source)) (.num 32 i)))))
            (.ret (.convert .truth b .no))
            .absent)),
        (.branch
          (.unary "!" i
            (.call b callRsSource
              [
                (.load m),
                (.convert .integral w8
                  (.op "&" i (.convert .integral i (.load (.var "lhs" w8))) (.num 127 i))),
                (.unary "&" "RsSpan *" left)]))
          (.ret (.convert .truth b .no))
          .absent),
        .branch
          (.op "&&" i (.group (.op "&" i (.convert .integral i (.load flags)) (.num 128 i)))
            (.group
              (.op "||" i
                (.unary "!" i
                  (.call b callRsSource [.load m, .load source, .unary "&" "RsSpan *" right]))
                (.op "!=" i (.load (.dot "len" sz right)) (.load (.dot "len" sz left))))))
          (.ret (.convert .truth b .no)) .absent,
        .declare
          [
            .initialized "mode" u
              (.convert .integral u
                (.op "&" i (.group (.op ">>" i (.convert .integral i (.load flags)) (.num 3 i)))
                  (.num 15 i)))],
        .ret
          (.convert .truth b
            (.op "&&" i (.op "<" i (.load mode) (.convert .integral u (.num 6 i)))
              (.convert .integral i
                (.call b callWriteUint
                  [
                    .load m,
                    .load dst,
                    .convert .integral w64
                      (.call w32 callRsReduce
                        [
                          .load mode,
                          .load left,
                          .load (.dot "data" "const uint8_t *" right),
                          .load source]),
                    .convert .integral u
                      (.op "+" i
                        (.group (.op "&" i (.convert .integral i (.load flags)) (.num 7 i)))
                        (.num 1 i)),
                    .convert .truth b .yes]))))]⟩

def rsSliceFields : Program :=
  let form : Expr := .param "form" u
  let r : Expr := .param "r" "Reader *"
  let raw : Expr := .var "raw" "RsSpan"
  let idx : Expr := .var "i" u
  let fieldVar : Expr := .var "field" w32
  let out : Expr := .param "out" "RsSlice *"
  let compact : Expr := .var "compact" b
  let flags : Expr := .var "flags" u
  let length : Expr := .var "length" u
  let code : Expr := .var "code" u
  let inferred : Expr := .var "inferred" u
  ⟨"rs_slice_fields", b, "static inline ", [.named "r" "Reader *", .named "form" u, .named "out" "RsSlice *"],
    .block
      [
        .declare [.named "raw" "RsSpan"],
        .branch
          (.op "||" i (.op "==" i (.load form) (.convert .integral u (.enumVal "RS_SLICE_PROGRAM")))
            (.op "==" i (.load form) (.convert .integral u (.enumVal "RS_SLICE_INDEXED"))))
          (.block
            [
              .branch
                (.unary "!" i
                  (.call b callRsTake
                    [.load r, .convert .integral sz (.num 4 i), .unary "&" "RsSpan *" raw]))
                (.ret (.convert .truth b .no)) .absent,
              .declare [.initialized "field" w32 (.convert .integral w32 (.num 0 i))],
              .forLoop (.declare [.initialized "i" u (.convert .integral u (.num 0 i))])
                (.op "<" i (.load idx) (.convert .integral u (.num 4 i)))
                (.unary "++" u idx)
                (.eval
                  (.op "=" w32 fieldVar
                    (.op "|" w32 (.group (.op "<<" w32 (.load fieldVar) (.num 8 i)))
                      (.convert .integral w32
                        (.convert .unqual w8
                          (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" raw))
                            (.load idx))))))),
              .eval
                (.op "=" "RsSlice" (.unary "*" "RsSlice" (.load out))
                  (.load
                    (.literal "RsSlice"
                      (.init "RsSlice"
                        [
                          .designator ".start" (.op ">>" w32 (.load fieldVar) (.num 10 i)),
                          .designator ".length"
                            (.op "&" w32 (.load fieldVar) (.convert .integral w32 (.num 1023 i))),
                          .designator ".width"
                            (.op "&" w32 (.load fieldVar) (.convert .integral w32 (.num 1023 i))),
                          .zero w8,
                          .designator ".program" (.convert .truth b .yes),
                          .designator ".indexed"
                            (.convert .truth b
                              (.op "==" i (.load form)
                                (.convert .integral u (.enumVal "RS_SLICE_INDEXED")))),
                          .designator ".bytes" (.convert .truth b .yes)])))),
              .ret
                (.convert .truth b
                  (.op "||" i
                    (.op ">" i (.load (.arrow "start" w32 (.load out)))
                      (.convert .integral w32 (.num 255 i)))
                    (.op ">" i (.load (.arrow "length" w32 (.load out)))
                      (.convert .integral w32 (.num 255 i)))))]) .absent,
        .declare
          [
            .initialized "compact" b
              (.convert .truth b
                (.op "==" i (.load form) (.convert .integral u (.enumVal "RS_SLICE_SHORT"))))],
        (.branch
          (.op "&&" i
            (.op "&&" i
              (.op "&&" i (.convert .integral i (.load compact))
                (.op "<" i (.load (.arrow "pos" sz (.load r)))
                  (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r))))))
              (.op "==" i
                (.group
                  (.op "&" i
                    (.convert .integral i
                      (.call w8
                        (.convert .function "uint8_t (*)(Reader *)" (.fn "rs_peek" "uint8_t (Reader *)"))
                        [(.load r)]))
                    (.num 15 i)))
                (.num 15 i)))
            (.op "!=" i
              (.group
                (.op "&" i
                  (.convert .integral i
                    (.call w8
                      (.convert .function "uint8_t (*)(Reader *)" (.fn "rs_peek" "uint8_t (Reader *)"))
                      [(.load r)]))
                  (.hex 0xb0 i)))
              (.hex 0x80 i)))
          (.block
            [
              (.branch
                (.unary "!" i
                  (.call b callRsTake
                    [(.load r), (.convert .integral sz (.num 2 i)), (.unary "&" "RsSpan *" raw)]))
                (.ret (.convert .truth b .no))
                .absent),
              (.declare
                [
                  (.initialized "tag" u
                    (.convert .integral u
                      (.convert .unqual w8
                        (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" raw)) (.num 0 i))))),
                  (.initialized "item" u
                    (.convert .integral u
                      (.convert .unqual w8
                        (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" raw)) (.num 1 i)))))]),
              (.declare
                [
                  (.initialized "n" u
                    (.op "|" u
                      (.group (.op "&" u (.load (.var "tag" u)) (.convert .integral u (.hex 0x30 i))))
                      (.group (.op "&" u (.load (.var "item" u)) (.convert .integral u (.num 15 i))))))]),
              (.declare
                [
                  (.initialized "bytes" b
                    (.convert .truth b
                      (.op ">=" i (.load (.var "tag" u)) (.convert .integral u (.hex 0xc0 i)))))]),
              (.branch
                (.op ">=" i (.load (.var "tag" u)) (.convert .integral u (.hex 0x80 i)))
                (.block
                  [
                    (.eval (.update "-=" u u (.var "n" u) (.convert .integral u (.num 15 i)))),
                    (.eval
                      (.op "=" "RsSlice"
                        (.unary "*" "RsSlice" (.load out))
                        (.load
                          (.literal "RsSlice"
                            (.init "RsSlice"
                              [
                                (.zero w32),
                                (.designator ".length" (.load (.var "n" u))),
                                (.designator ".width"
                                  (.cond u
                                    (.convert .integral i (.load (.var "bytes" b)))
                                    (.load (.var "n" u))
                                    (.op "/" u
                                      (.group
                                        (.op "+" u (.load (.var "n" u)) (.convert .integral u (.num 7 i))))
                                      (.convert .integral u (.num 8 i))))),
                                (.designator ".selector"
                                  (.convert .integral w8 (.op ">>" u (.load (.var "item" u)) (.num 4 i)))),
                                (.zero b),
                                (.designator ".indexed" (.convert .truth b .yes)),
                                (.designator ".bytes" (.load (.var "bytes" b)))])))))])
                (.block
                  [
                    (.eval
                      (.op "=" "RsSlice"
                        (.unary "*" "RsSlice" (.load out))
                        (.load
                          (.literal "RsSlice"
                            (.init "RsSlice"
                              [
                                (.designator ".start"
                                  (.cond u
                                    (.op "<" i (.load (.var "tag" u)) (.convert .integral u (.num 64 i)))
                                    (.load (.var "n" u))
                                    (.convert .integral u (.num 0 i)))),
                                (.designator ".length"
                                  (.cond u
                                    (.op "<" i (.load (.var "tag" u)) (.convert .integral u (.num 64 i)))
                                    (.convert .integral u (.num 1 i))
                                    (.load (.var "n" u)))),
                                (.designator ".width" (.convert .integral w32 (.num 8 i))),
                                (.designator ".selector"
                                  (.convert .integral w8 (.op ">>" u (.load (.var "item" u)) (.num 4 i)))),
                                (.zero b),
                                (.zero b),
                                (.zero b)])))))])),
              (.ret (.convert .truth b .yes))])
          .absent),
        .branch
          (.unary "!" i
            (.call b callRsTake
              [
                .load r,
                .convert .integral sz
                  (.cond i (.convert .integral i (.load compact)) (.num 3 i) (.num 4 i)),
                .unary "&" "RsSpan *" raw])) (.ret (.convert .truth b .no)) .absent,
        .declare
          [
            .initialized "flags" u
              (.convert .integral u
                (.convert .unqual w8
                  (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" raw)) (.num 0 i)))),
            .initialized "length" u
              (.convert .integral u
                (.convert .unqual w8
                  (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" raw)) (.num 2 i))))],
        .declare
          [
            .initialized "inferred" u
              (.cond u (.op "&" u (.load flags) (.convert .integral u (.num 128 i))) (.load length)
                (.cond u (.load length)
                  (.op "/" u (.group (.op "+" u (.load length) (.convert .integral u (.num 7 i))))
                    (.convert .integral u (.num 8 i)))
                  (.convert .integral u (.num 1 i))))],
        .eval
          (.op "=" "RsSlice" (.unary "*" "RsSlice" (.load out))
            (.load
              (.literal "RsSlice"
                (.init "RsSlice"
                  [
                    .designator ".start"
                      (.convert .integral w32
                        (.convert .unqual w8
                          (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" raw))
                            (.num 1 i)))),
                    .designator ".length" (.load length),
                    .zero w32,
                    .designator ".selector"
                      (.convert .integral w8
                        (.op "&" u (.load flags)
                          (.group
                            (.convert .integral u
                              (.cond i (.convert .integral i (.load compact)) (.num 15 i)
                                (.num 63 i)))))),
                    .designator ".program"
                      (.convert .truth b
                        (.op "&&" i (.convert .integral i (.load compact))
                          (.group
                            (.op "||" i
                              (.op "==" i (.load flags) (.convert .integral u (.hex 0x8f i)))
                              (.op "==" i (.load flags) (.convert .integral u (.hex 0xcf i))))))),
                    .designator ".indexed"
                      (.convert .truth b
                        (.op "!=" i
                          (.group (.op "&" u (.load flags) (.convert .integral u (.num 64 i))))
                          (.convert .integral u (.num 0 i)))),
                    .designator ".bytes"
                      (.convert .truth b
                        (.op "!=" i
                          (.group (.op "&" u (.load flags) (.convert .integral u (.num 128 i))))
                          (.convert .integral u (.num 0 i))))])))),
        .branch (.load compact)
          (.block
            [
              .declare
                [
                  .initialized "code" u
                    (.op "&" u (.group (.op ">>" u (.load flags) (.num 4 i)))
                      (.convert .integral u (.num 3 i)))],
              .eval
                (.op "=" w32 (.arrow "width" w32 (.load out))
                  (.cond u (.load code) (.op "<<" u (.num 1 u) (.load code)) (.load inferred))),
              .ret
                (.convert .truth b
                  (.op "||" i (.unary "!" i (.load code))
                    (.op "!=" i (.load (.arrow "width" w32 (.load out))) (.load inferred))))])
          .absent,
        .eval
          (.op "=" w32 (.arrow "width" w32 (.load out))
            (.convert .integral w32
              (.convert .unqual w8
                (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" raw)) (.num 3 i))))),
        .ret
          (.convert .truth b
            (.op "||" i
              (.op ">=" i (.convert .integral i (.load (.arrow "selector" w8 (.load out))))
                (.num 15 i))
              (.group
                (.op "&&" i
                  (.op "&&" i
                    (.op "&&" i
                      (.op "!=" i (.load (.arrow "width" w32 (.load out))) (.load inferred))
                      (.op "!=" i (.load (.arrow "width" w32 (.load out)))
                        (.convert .integral w32 (.num 2 i))))
                    (.op "!=" i (.load (.arrow "width" w32 (.load out)))
                      (.convert .integral w32 (.num 4 i))))
                  (.op "!=" i (.load (.arrow "width" w32 (.load out)))
                    (.convert .integral w32 (.num 8 i)))))))]⟩

def rsHashFields : Program :=
  let r : Expr := .param "r" "Reader *"
  let fieldVar : Expr := .var "field" w8
  let width : Expr := .param "width" "uint8_t *"
  let count : Expr := .param "count" "uint8_t *"
  ⟨"rs_hash_fields", b, "static inline ", [.named "r" "Reader *", .named "width" "uint8_t *", .named "count" "uint8_t *"],
    .block
      [
        .declare [.named "field" w8],
        .branch (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" fieldVar]))
          (.ret (.convert .truth b .no)) .absent,
        .eval
          (.op "=" w8 (.unary "*" w8 (.load width))
            (.convert .integral w8
              (.op "+" i (.group (.op "&" i (.convert .integral i (.load fieldVar)) (.num 31 i)))
                (.num 1 i)))),
        .eval
          (.op "=" w8 (.unary "*" w8 (.load count))
            (.convert .integral w8 (.op ">>" i (.convert .integral i (.load fieldVar)) (.num 5 i)))),
        .branch (.load (.unary "*" w8 (.load count))) (.ret (.convert .truth b .yes)) .absent,
        .ret
          (.convert .truth b
            (.op "&&" i (.convert .integral i (.call b callRsByte [.load r, .load count]))
              (.group
                (.op "||" i
                  (.op "==" i (.convert .integral i (.load (.unary "*" w8 (.load count))))
                    (.num 0 i))
                  (.op ">" i (.convert .integral i (.load (.unary "*" w8 (.load count)))) (.num 7 i))))))]⟩

def rsEqualityField : Program :=
  let r : Expr := .param "r" "Reader *"
  let tag : Expr := .param "tag" "uint8_t *"
  let length : Expr := .var "length" w8
  let literal : Expr := .param "literal" "RsSpan *"
  ⟨"rs_equality_field", b, "static inline ", [.named "r" "Reader *", .named "tag" "uint8_t *", .named "literal" "RsSpan *"],
    .block
      [
        .branch (.unary "!" i (.call b callRsByte [.load r, .load tag]))
          (.ret (.convert .truth b .no)) .absent,
        .branch (.op "<" i (.convert .integral i (.load (.unary "*" w8 (.load tag)))) (.num 128 i))
          (.ret (.convert .truth b .yes)) .absent,
        .declare
          [
            .initialized "length" w8
              (.convert .integral w8
                (.op "-" i (.convert .integral i (.load (.unary "*" w8 (.load tag)))) (.num 128 i)))],
        .branch
          (.op "&&" i
            (.op "==" i (.convert .integral i (.load (.unary "*" w8 (.load tag)))) (.num 255 i))
            (.group
              (.op "||" i
                (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" length]))
                (.op "<" i (.convert .integral i (.load length)) (.num 127 i)))))
          (.ret (.convert .truth b .no)) .absent,
        .ret (.call b callRsTake [.load r, .convert .integral sz (.load length), .load literal])]⟩

def headerPrograms := [rsSliceFields, rsHashFields, rsEqualityField]

def programs := [
  field,
  digits,
  writeUint,
  readUint,
  joinBits,
  join,
  verifyEqual,
  sighash,
  rsBaseOp,
  rsPackedSlice,
  reduceBytes]

end RegScript.RestrictedC.Verifier.Value
