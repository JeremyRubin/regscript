import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Routine

private def callAppendResult : Expr :=
  (.convert .function "_Bool (*)(Machine *, ResultTape *, RsSpan)"
    (.fn "append_result" "_Bool (Machine *, ResultTape *, RsSpan)"))
private def callDebit : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
private def callEarlierResult : Expr :=
  (.convert .function "RsSpan (*)(const ResultTape *, uint32_t)"
    (.fn "earlier_result" "RsSpan (const ResultTape *, uint32_t)"))
private def callFree : Expr :=
  (.convert .function "void (*)(void *)" (.fn "free" "void (void *)"))
private def callInvokeRoutine : Expr :=
  (.convert .function "_Bool (*)(Machine *, const Routine *, unsigned int, uint32_t *, ResultTape *, Reader *)"
    (.fn "invoke_routine" "_Bool (Machine *, const Routine *, unsigned int, uint32_t *, ResultTape *, Reader *)"))
private def callMalloc : Expr :=
  (.convert .function "void *(*)(unsigned long)" (.fn "malloc" "void *(unsigned long)"))
private def callMemcpy : Expr :=
  (.convert .function "void *(*)(void *, const void *, unsigned long)"
    (.fn "memcpy" "void *(void *, const void *, unsigned long)"))
private def callMemset : Expr :=
  (.convert .function "void *(*)(void *, int, unsigned long)"
    (.fn "memset" "void *(void *, int, unsigned long)"))
private def callRsByte : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
private def callRsDebugExit : Expr :=
  (.convert .function "void (*)(const Machine *)" (.fn "rs_debug_exit" "void (const Machine *)"))
private def callRsDebugSchedule : Expr :=
  (.convert .function "void (*)(const Machine *, const uint8_t *)"
    (.fn "rs_debug_schedule" "void (const Machine *, const uint8_t *)"))
private def callRsSource : Expr :=
  (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
    (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)"))
private def callRsTake : Expr :=
  (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
    (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
private def callRsUleb32 : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint32_t *)"
    (.fn "rs_uleb32" "_Bool (Reader *, uint32_t *)"))
private def callRsWriteValue : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
    (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
private def callRunSchedule : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader, const Routine *, uint32_t, unsigned int, ResultTape *)"
    (.fn "run_schedule" "_Bool (Machine *, Reader, const Routine *, uint32_t, unsigned int, ResultTape *)"))
private def callScanRoutine : Expr :=
  (.convert .function "_Bool (*)(Machine *, Routine *)"
    (.fn "scan_routine" "_Bool (Machine *, Routine *)"))
private def callStartWalk : Expr :=
  (.convert .function "void (*)(WalkState *, RsSpan)" (.fn "start_walk" "void (WalkState *, RsSpan)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))
private def callWalkStep : Expr :=
  (.convert .function "Outcome (*)(Machine *, RsSpan, _Bool, Layout *, WalkState *)"
    (.fn "walk_step" "Outcome (Machine *, RsSpan, _Bool, Layout *, WalkState *)"))

def scanRoutine : Program :=
  let s : Expr := (.var "s" "WalkState")
  let vDef : Expr := (.param "def" "Routine *")
  let pos : Expr := (.var "pos" sz)
  let m : Expr := (.param "m" "Machine *")
  ⟨"scan_routine", b, "static ", [(.named "m" "Machine *"), (.named "def" "Routine *")],
    (.block
      [
        (.declare [(.named "s" "WalkState")]),
        (.eval
          (.call "void" callStartWalk
            [(.unary "&" "WalkState *" s), (.load (.arrow "body" "RsSpan" (.load vDef)))])),
        (.eval (.op "=" u (.arrow "repeat_depth" u (.load vDef)) (.convert .integral u (.num 0 i)))),
        (.whileLoop
          (.op "||" i
            (.load (.dot "depth" u s))
            (.op "!=" i
              (.load (.dot "pos" sz (.dot "reader" "Reader" s)))
              (.load (.dot "len" sz (.dot "bytes" "RsSpan" (.dot "reader" "Reader" s))))))
          (.block
            [
              (.declare [(.initialized "pos" sz (.load (.dot "pos" sz (.dot "reader" "Reader" s))))]),
              (.branch
                (.op "&&" i
                  (.op "&&" i
                    (.op ">=" i
                      (.op "-" sz
                        (.load (.dot "len" sz (.dot "bytes" "RsSpan" (.dot "reader" "Reader" s))))
                        (.load pos))
                      (.convert .integral sz (.num 2 i)))
                    (.op "==" i
                      (.convert .integral i
                        (.convert .unqual w8
                          (.index "const uint8_t"
                            (.load
                              (.dot "data" "const uint8_t *" (.arrow "body" "RsSpan" (.load vDef))))
                            (.load pos))))
                      (.hex 0xb0 i)))
                  (.op "==" i
                    (.convert .integral i
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load
                            (.dot "data" "const uint8_t *" (.arrow "body" "RsSpan" (.load vDef))))
                          (.op "+" sz (.load pos) (.convert .integral sz (.num 1 i))))))
                    (.enumVal "P_SIGSITE")))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.op "!=" i
                  (.convert .integral u
                    (.call "Outcome" callWalkStep
                      [
                        (.load m),
                        (.load (.arrow "body" "RsSpan" (.load vDef))),
                        (.convert .truth b .yes),
                        (.convert .nullPtr "Layout *" .null),
                        (.unary "&" "WalkState *" s)]))
                  (.convert .integral u (.enumVal "WALK_MORE")))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.op ">" i (.load (.dot "loops" u s)) (.load (.arrow "repeat_depth" u (.load vDef))))
                (.eval (.op "=" u (.arrow "repeat_depth" u (.load vDef)) (.load (.dot "loops" u s))))
                .absent)])),
        (.ret (.convert .truth b .yes))])⟩

def appendResult : Program :=
  let tape : Expr := (.param "tape" "ResultTape *")
  let value : Expr := (.param "value" "RsSpan")
  let occupied : Expr := (.var "occupied" sz)
  let m : Expr := (.param "m" "Machine *")
  ⟨"append_result", b, "static ", [(.named "m" "Machine *"), (.named "tape" "ResultTape *"), (.named "value" "RsSpan")],
    (.block
      [
        (.declare
          [
            (.initialized "occupied" sz
              (.op "+" "unsigned long"
                (.convert .integral "unsigned long" (.load (.arrow "used" w32 (.load tape))))
                (.op "*" "unsigned long"
                  (.sizeOfTy w32)
                  (.convert .integral "unsigned long" (.load (.arrow "count" w32 (.load tape)))))))]),
        (.branch
          (.op "||" i
            (.op ">" i
              (.op "+" "unsigned long" (.sizeOfTy w32) (.load (.dot "len" sz value)))
              (.op "-" sz
                (.convert .integral sz (.load (.arrow "capacity" w32 (.load tape))))
                (.load occupied)))
            (.unary "!" i
              (.call b callDebit
                [
                  (.load m),
                  (.call sz callUnits
                    [(.load (.dot "len" sz value)), (.convert .integral sz (.num 8 i))])])))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.update "+=" w32 w32
            (.arrow "used" w32 (.load tape))
            (.cast .integral w32 (.load (.dot "len" sz value))))),
        (.branch
          (.load (.dot "len" sz value))
          (.eval
            (.call "void *" callMemcpy
              [
                (.convert .bit "void *"
                  (.op "-" "uint8_t *"
                    (.op "+" "uint8_t *"
                      (.load (.arrow "bytes" "uint8_t *" (.load tape)))
                      (.load (.arrow "capacity" w32 (.load tape))))
                    (.load (.arrow "used" w32 (.load tape))))),
                (.convert .bit "const void *" (.load (.dot "data" "const uint8_t *" value))),
                (.load (.dot "len" sz value))]))
          .absent),
        (.eval
          (.call "void *" callMemcpy
            [
              (.convert .bit "void *"
                (.op "+" "uint8_t *"
                  (.load (.arrow "bytes" "uint8_t *" (.load tape)))
                  (.op "*" "unsigned long"
                    (.sizeOfTy w32)
                    (.convert .integral "unsigned long" (.load (.arrow "count" w32 (.load tape))))))),
              (.convert .bit "const void *"
                (.unary "&" "uint32_t *" (.arrow "used" w32 (.load tape)))),
              (.sizeOfExpr (.group (.arrow "used" w32 (.load tape))))])),
        (.eval (.unary "++" w32 (.arrow "count" w32 (.load tape)))),
        (.ret (.convert .truth b .yes))])⟩

def earlierResult : Program :=
  let tape : Expr := (.param "tape" "const ResultTape *")
  let distance : Expr := (.param "distance" w32)
  let index : Expr := (.var "index" w32)
  let start : Expr := (.var "start" w32)
  let offset : Expr := (.var "offset" "const uint8_t *")
  let vEnd : Expr := (.var "end" w32)
  ⟨"earlier_result", "RsSpan", "static ", [(.named "tape" "const ResultTape *"), (.named "distance" w32)],
    (.block
      [
        (.declare
          [
            (.initialized "index" w32
              (.op "-" w32
                (.convert .unqual w32 (.arrow "count" "const uint32_t" (.load tape)))
                (.load distance)))]),
        (.declare
          [
            (.initialized "offset" "const uint8_t *"
              (.convert .noop "const uint8_t *"
                (.op "+" "uint8_t *"
                  (.convert .unqual "uint8_t *" (.arrow "bytes" "uint8_t *const" (.load tape)))
                  (.op "*" "unsigned long"
                    (.sizeOfTy w32)
                    (.convert .integral "unsigned long" (.load index))))))]),
        (.declare
          [(.initialized "start" w32 (.convert .integral w32 (.num 0 i))), (.named "end" w32)]),
        (.branch
          (.load index)
          (.eval
            (.call "void *" callMemcpy
              [
                (.convert .bit "void *" (.unary "&" "uint32_t *" start)),
                (.convert .bit "const void *"
                  (.op "-" "const uint8_t *" (.load offset) (.sizeOfExpr (.group start)))),
                (.sizeOfExpr (.group start))]))
          .absent),
        (.eval
          (.call "void *" callMemcpy
            [
              (.convert .bit "void *" (.unary "&" "uint32_t *" vEnd)),
              (.convert .bit "const void *" (.load offset)),
              (.sizeOfExpr (.group vEnd))])),
        (.ret
          (.load
            (.literal "RsSpan"
              (.init "RsSpan"
                [
                  (.convert .noop "const uint8_t *"
                    (.op "-" "uint8_t *"
                      (.op "+" "uint8_t *"
                        (.convert .unqual "uint8_t *" (.arrow "bytes" "uint8_t *const" (.load tape)))
                        (.convert .unqual w32 (.arrow "capacity" "const uint32_t" (.load tape))))
                      (.load vEnd))),
                  (.convert .integral sz (.op "-" w32 (.load vEnd) (.load start)))]))))])⟩

def invokeRoutine : Program :=
  let iteration : Expr := (.param "iteration" u)
  let enclosing : Expr := (.var "enclosing" u)
  let vDef : Expr := (.param "def" "const Routine *")
  let vI : Expr := (.var "i" u)
  let r : Expr := (.param "r" "Reader *")
  let selector : Expr := (.var "selector" w32)
  let size : Expr := (.var "size" w32)
  let value : Expr := (.var "value" "RsSpan")
  let predictors : Expr := (.param "predictors" "uint32_t *")
  let delta : Expr := (.var "delta" "int64_t")
  let distance : Expr := (.var "distance" "int64_t")
  let tape : Expr := (.param "tape" "ResultTape *")
  let m : Expr := (.param "m" "Machine *")
  let s : Expr := (.var "s" "WalkState")
  ⟨"invoke_routine", b, "static ", [
      (.named "m" "Machine *"),
      (.named "def" "const Routine *"),
      (.named "iteration" u),
      (.named "predictors" "uint32_t *"),
      (.named "tape" "ResultTape *"),
      (.named "r" "Reader *")],
    (.block
      [
        (.declare
          [
            (.initialized "enclosing" u
              (.convert .integral u (.op "<" i (.load iteration) (.convert .integral u (.num 256 i)))))]),
        (.branch
          (.op ">" i
            (.op "+" u
              (.load enclosing)
              (.convert .unqual u (.arrow "repeat_depth" "const unsigned int" (.load vDef))))
            (.convert .integral u (.enumVal "MAX_REPEAT")))
          (.ret (.convert .truth b .no))
          .absent),
        (.forLoop
          (.declare [(.initialized "i" u (.convert .integral u (.num 0 i)))])
          (.op "<" i
            (.load vI)
            (.convert .unqual u (.arrow "arity" "const unsigned int" (.load vDef))))
          (.unary "++" u vI)
          (.block
            [
              (.declare [(.named "selector" w32)]),
              (.declare [(.named "value" "RsSpan")]),
              (.branch
                (.unary "!" i (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" selector)]))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.op "==" i (.load selector) (.convert .integral w32 (.num 0 i)))
                (.block
                  [
                    (.declare [(.named "size" w32)]),
                    (.branch
                      (.op "||" i
                        (.op "||" i
                          (.unary "!" i
                            (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" size)]))
                          (.op ">" i
                            (.load size)
                            (.convert .integral w32 (.enumVal "RS_VALUE_BYTES"))))
                        (.unary "!" i
                          (.call b callRsTake
                            [
                              (.load r),
                              (.convert .integral sz (.load size)),
                              (.unary "&" "RsSpan *" value)])))
                      (.ret (.convert .truth b .no))
                      .absent)])
                (.block
                  [
                    (.declare
                      [
                        (.initialized "delta" "int64_t"
                          (.cast .integral "int64_t"
                            (.group
                              (.op "/" w32 (.load selector) (.convert .integral w32 (.num 2 i))))))]),
                    (.declare
                      [
                        (.initialized "distance" "int64_t"
                          (.op "+" "int64_t"
                            (.convert .integral "int64_t"
                              (.load (.index w32 (.load predictors) (.load vI))))
                            (.group
                              (.cond "int64_t"
                                (.op "&" w32 (.load selector) (.convert .integral w32 (.num 1 i)))
                                (.load delta)
                                (.unary "-" "int64_t" (.load delta))))))]),
                    (.branch
                      (.op "||" i
                        (.op "<" i (.load distance) (.convert .integral "int64_t" (.num 1 i)))
                        (.op ">" i
                          (.load distance)
                          (.convert .integral "int64_t" (.load (.arrow "count" w32 (.load tape))))))
                      (.ret (.convert .truth b .no))
                      .absent),
                    (.eval
                      (.op "=" w32
                        (.index w32 (.load predictors) (.load vI))
                        (.cast .integral w32 (.load distance)))),
                    (.eval
                      (.op "=" "RsSpan" value
                        (.call "RsSpan" callEarlierResult
                          [
                            (.convert .noop "const ResultTape *" (.load tape)),
                            (.cast .integral w32 (.load distance))])))])),
              (.branch
                (.op "||" i
                  (.unary "!" i
                    (.call b callDebit
                      [
                        (.load m),
                        (.call sz callUnits
                          [(.load (.dot "len" sz value)), (.convert .integral sz (.num 8 i))])]))
                  (.unary "!" i (.call b callRsWriteValue [(.load m), (.load vI), (.load value)])))
                (.ret (.convert .truth b .no))
                .absent)])),
        (.declare [(.named "s" "WalkState")]),
        (.eval
          (.call "void" callStartWalk
            [
              (.unary "&" "WalkState *" s),
              (.convert .unqual "RsSpan" (.arrow "body" "const RsSpan" (.load vDef)))])),
        (.comment "Reserve the enclosing schedule loop's depth and ordinal. The walk stops before trying to unwind it. Only local frames are accessed."),
        (.eval (.op "=" u (.dot "depth" u s) (.op "=" u (.dot "loops" u s) (.load enclosing)))),
        (.eval
          (.op "=" b
            (.arrow "in_loop" b (.load m))
            (.convert .truth b (.op "!=" i (.load enclosing) (.convert .integral u (.num 0 i)))))),
        (.eval (.op "=" w8 (.arrow "ordinal" w8 (.load m)) (.cast .integral w8 (.load iteration)))),
        (.branch
          (.load enclosing)
          (.eval
            (.op "=" w8
              (.index w8 (.convert .array "uint8_t *" (.dot "ordinals" "uint8_t[4]" s)) (.num 0 i))
              (.cast .integral w8 (.load iteration))))
          .absent),
        (.whileLoop
          (.op "||" i
            (.op ">" i (.load (.dot "depth" u s)) (.load enclosing))
            (.op "!=" i
              (.load (.dot "pos" sz (.dot "reader" "Reader" s)))
              (.load (.dot "len" sz (.dot "bytes" "RsSpan" (.dot "reader" "Reader" s))))))
          (.block
            [
              (.branch
                (.op "!=" i
                  (.convert .integral u
                    (.call "Outcome" callWalkStep
                      [
                        (.load m),
                        (.convert .unqual "RsSpan" (.arrow "body" "const RsSpan" (.load vDef))),
                        (.convert .truth b .no),
                        (.convert .nullPtr "Layout *" .null),
                        (.unary "&" "WalkState *" s)]))
                  (.convert .integral u (.enumVal "WALK_MORE")))
                (.ret (.convert .truth b .no))
                .absent)])),
        (.forLoop
          (.declare [(.initialized "i" u (.convert .integral u (.num 0 i)))])
          (.op "<" i
            (.load vI)
            (.convert .unqual u (.arrow "returns" "const unsigned int" (.load vDef))))
          (.unary "++" u vI)
          (.block
            [
              (.declare [(.named "value" "RsSpan")]),
              (.comment "The body has consumed its borrowed reads. Copy each return to the tape before reusing the external backend's operand buffer."),
              (.branch
                (.load
                  (.arrow "external" "const RsExternalCells *"
                    (.load (.arrow "w" "RsWorkspace *" (.load m)))))
                (.eval
                  (.call "void"
                    (.convert .unqual "void (*)(RsWorkspace *)"
                      (.arrow "release_reads" "void (*const)(RsWorkspace *)"
                        (.load
                          (.arrow "external" "const RsExternalCells *"
                            (.load (.arrow "w" "RsWorkspace *" (.load m)))))))
                    [(.load (.arrow "w" "RsWorkspace *" (.load m)))]))
                .absent),
              (.branch
                (.op "||" i
                  (.unary "!" i
                    (.call b callRsSource
                      [
                        (.load m),
                        (.cast .integral w8
                          (.group
                            (.op "+" u
                              (.convert .unqual u (.arrow "arity" "const unsigned int" (.load vDef)))
                              (.load vI)))),
                        (.unary "&" "RsSpan *" value)]))
                  (.unary "!" i (.call b callAppendResult [(.load m), (.load tape), (.load value)])))
                (.ret (.convert .truth b .no))
                .absent)])),
        (.ret (.convert .truth b .yes))])⟩

def runSchedule : Program :=
  let slots : Expr := (.param "slots" u)
  let predictors : Expr := (.var "predictors" "uint32_t[3825]")
  let m : Expr := (.param "m" "Machine *")
  let predictorBytes : Expr := (.var "predictor_bytes" sz)
  let r : Expr := (.param "r" "Reader")
  let token : Expr := (.var "token" w32)
  let vRepeat : Expr := (.var "repeat" w32)
  let loopStart : Expr := (.var "loop_start" sz)
  let prefixCount : Expr := (.var "prefix_count" w32)
  let tape : Expr := (.param "tape" "ResultTape *")
  let prefixUsed : Expr := (.var "prefix_used" w32)
  let vI : Expr := (.var "i" w32)
  let distance : Expr := (.var "distance" w32)
  let ordinal : Expr := (.var "ordinal" w32)
  let selected : Expr := (.var "selected" w32)
  let count : Expr := (.param "count" w32)
  let defs : Expr := (.param "defs" "const Routine *")
  let vDef : Expr := (.var "def" "const Routine *")
  ⟨"run_schedule", b, "static ", [
      (.named "m" "Machine *"),
      (.named "r" "Reader"),
      (.named "defs" "const Routine *"),
      (.named "count" w32),
      (.named "slots" u),
      (.named "tape" "ResultTape *")],
    (.block
      [
        (.declare
          [(.mk "predictors" "uint32_t[3825]" none (some "MAX_ROUTINES * RS_REGISTERS") false)]),
        (.declare
          [
            (.initialized "repeat" w32 (.convert .integral w32 (.num 0 i))),
            (.initialized "ordinal" w32 (.convert .integral w32 (.num 0 i))),
            (.initialized "prefix_count" w32 (.convert .integral w32 (.num 0 i))),
            (.initialized "prefix_used" w32 (.convert .integral w32 (.num 0 i)))]),
        (.declare [(.initialized "loop_start" sz (.convert .integral sz (.num 0 i)))]),
        (.declare
          [
            (.initialized "predictor_bytes" sz
              (.op "*" "unsigned long"
                (.convert .integral "unsigned long" (.load slots))
                (.sizeOfExpr (.group (.unary "*" w32 (.convert .array "uint32_t *" predictors))))))]),
        (.branch
          (.unary "!" i
            (.call b callDebit
              [
                (.load m),
                (.call sz callUnits [(.load predictorBytes), (.convert .integral sz (.num 8 i))])]))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.call "void *" callMemset
            [
              (.convert .bit "void *" (.convert .array "uint32_t *" predictors)),
              (.num 0 i),
              (.load predictorBytes)])),
        (.whileLoop
          (.op "<" i (.load (.dot "pos" sz r)) (.load (.dot "len" sz (.dot "bytes" "RsSpan" r))))
          (.block
            [
              (.debug
                (.eval
                  (.call "void" callRsDebugSchedule
                    [
                      (.convert .noop "const Machine *" (.load m)),
                      (.op "+" "const uint8_t *"
                        (.load (.dot "data" "const uint8_t *" (.dot "bytes" "RsSpan" r)))
                        (.load (.dot "pos" sz r)))]))),
              (.declare [(.named "token" w32)]),
              (.branch
                (.op "||" i
                  (.unary "!" i (.call b callDebit [(.load m), (.convert .integral sz (.num 1 i))]))
                  (.unary "!" i
                    (.call b callRsUleb32
                      [(.unary "&" "Reader *" r), (.unary "&" "uint32_t *" token)])))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.unary "!" i (.load token))
                (.block
                  [
                    (.branch
                      (.op "||" i
                        (.op "||" i
                          (.op "||" i
                            (.op "||" i
                              (.load vRepeat)
                              (.unary "!" i
                                (.call b callRsUleb32
                                  [(.unary "&" "Reader *" r), (.unary "&" "uint32_t *" vRepeat)])))
                            (.unary "!" i (.load vRepeat)))
                          (.op ">" i (.load vRepeat) (.convert .integral w32 (.num 256 i))))
                        (.op "==" i
                          (.load (.dot "pos" sz r))
                          (.load (.dot "len" sz (.dot "bytes" "RsSpan" r)))))
                      (.ret (.convert .truth b .no))
                      .absent),
                    (.eval (.op "=" sz loopStart (.load (.dot "pos" sz r)))),
                    (.eval (.op "=" w32 prefixCount (.load (.arrow "count" w32 (.load tape))))),
                    (.eval (.op "=" w32 prefixUsed (.load (.arrow "used" w32 (.load tape)))))])
                (.branch
                  (.op "==" i (.load token) (.convert .integral w32 (.num 1 i)))
                  (.block
                    [
                      (.branch
                        (.op "||" i
                          (.unary "!" i (.load vRepeat))
                          (.unary "!" i
                            (.call b callDebit [(.load m), (.convert .integral sz (.load vRepeat))])))
                        (.ret (.convert .truth b .no))
                        .absent),
                      (.declare [(.initialized "selected" w32 (.convert .integral w32 (.num 0 i)))]),
                      (.forLoop
                        (.declare [(.initialized "i" w32 (.convert .integral w32 (.num 0 i)))])
                        (.op "<" i (.load vI) (.load vRepeat))
                        (.unary "++" w32 vI)
                        (.block
                          [
                            (.declare [(.named "distance" w32)]),
                            (.branch
                              (.op "||" i
                                (.op "||" i
                                  (.unary "!" i
                                    (.call b callRsUleb32
                                      [(.unary "&" "Reader *" r), (.unary "&" "uint32_t *" distance)]))
                                  (.unary "!" i (.load distance)))
                                (.op ">" i (.load distance) (.load (.arrow "count" w32 (.load tape)))))
                              (.ret (.convert .truth b .no))
                              .absent),
                            (.branch
                              (.op "==" i (.load vI) (.load ordinal))
                              (.eval (.op "=" w32 selected (.load distance)))
                              .absent)])),
                      (.branch
                        (.unary "!" i
                          (.call b callAppendResult
                            [
                              (.load m),
                              (.load tape),
                              (.call "RsSpan" callEarlierResult
                                [(.convert .noop "const ResultTape *" (.load tape)), (.load selected)])]))
                        (.ret (.convert .truth b .no))
                        .absent)])
                  (.block
                    [
                      (.branch
                        (.op ">=" i
                          (.op "-" w32 (.load token) (.convert .integral w32 (.num 2 i)))
                          (.load count))
                        (.ret (.convert .truth b .no))
                        .absent),
                      (.declare
                        [
                          (.initialized "def" "const Routine *"
                            (.unary "&" "const Routine *"
                              (.index "const Routine"
                                (.load defs)
                                (.op "-" w32 (.load token) (.convert .integral w32 (.num 2 i))))))]),
                      (.branch
                        (.unary "!" i
                          (.call b callInvokeRoutine
                            [
                              (.load m),
                              (.load vDef),
                              (.cond w32
                                (.load vRepeat)
                                (.load ordinal)
                                (.convert .integral w32 (.num 256 i))),
                              (.op "+" "uint32_t *"
                                (.convert .array "uint32_t *" predictors)
                                (.convert .unqual u
                                  (.arrow "first_predictor" "const unsigned int" (.load vDef)))),
                              (.load tape),
                              (.unary "&" "Reader *" r)]))
                        (.ret (.convert .truth b .no))
                        .absent)]))),
              (.branch
                (.op "&&" i
                  (.op "&&" i
                    (.load vRepeat)
                    (.op "==" i
                      (.load (.dot "pos" sz r))
                      (.load (.dot "len" sz (.dot "bytes" "RsSpan" r)))))
                  (.op "<" i (.unary "++" w32 ordinal) (.load vRepeat)))
                (.block
                  [
                    (.eval (.op "=" sz (.dot "pos" sz r) (.load loopStart))),
                    (.eval (.op "=" w32 (.arrow "used" w32 (.load tape)) (.load prefixUsed))),
                    (.eval (.op "=" w32 (.arrow "count" w32 (.load tape)) (.load prefixCount)))])
                .absent),
              (.branch
                (.op "&&" i (.load vRepeat) (.op "==" i (.load (.dot "pos" sz r)) (.load loopStart)))
                (.block
                  [
                    (.branch
                      (.unary "!" i
                        (.call b callDebit
                          [
                            (.load m),
                            (.call sz callUnits
                              [(.load predictorBytes), (.convert .integral sz (.num 8 i))])]))
                      (.ret (.convert .truth b .no))
                      .absent),
                    (.eval
                      (.call "void *" callMemset
                        [
                          (.convert .bit "void *" (.convert .array "uint32_t *" predictors)),
                          (.num 0 i),
                          (.load predictorBytes)]))])
                .absent)])),
        (.ret (.convert .truth b .yes))])⟩

def runRoutines : Program :=
  let program : Expr := (.param "program" "RsSpan")
  let r : Expr := (.var "r" "Reader")
  let count : Expr := (.var "count" w32)
  let vI : Expr := (.var "i" w32)
  let defs : Expr := (.var "defs" "Routine[255]")
  let m : Expr := (.param "m" "Machine *")
  let arity : Expr := (.var "arity" w8)
  let returns : Expr := (.var "returns" w8)
  let size : Expr := (.var "size" w32)
  let vDef : Expr := (.var "def" "Routine *")
  let slots : Expr := (.var "slots" u)
  let physical : Expr := (.param "physical" sz)
  let capacity : Expr := (.var "capacity" w32)
  let tape : Expr := (.var "tape" "ResultTape")
  let ok : Expr := (.var "ok" b)
  ⟨"run_routines", b, "static ", [(.named "m" "Machine *"), (.named "program" "RsSpan"), (.named "physical" sz)],
    (.block
      [
        (.declare
          [
            (.initialized "r" "Reader"
              (.init "Reader" [(.load program), (.convert .integral sz (.num 0 i))]))]),
        (.declare [(.named "count" w32)]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.unary "!" i
                (.call b callRsUleb32 [(.unary "&" "Reader *" r), (.unary "&" "uint32_t *" count)]))
              (.unary "!" i (.load count)))
            (.op ">" i (.load count) (.convert .integral w32 (.enumVal "MAX_ROUTINES"))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.mk "defs" "Routine[255]" none (some "MAX_ROUTINES") false)]),
        (.declare [(.initialized "slots" u (.convert .integral u (.num 0 i)))]),
        (.forLoop
          (.declare [(.initialized "i" w32 (.convert .integral w32 (.num 0 i)))])
          (.op "<" i (.load vI) (.load count))
          (.unary "++" w32 vI)
          (.block
            [
              (.declare [(.named "arity" w8), (.named "returns" w8)]),
              (.declare [(.named "size" w32)]),
              (.declare
                [
                  (.initialized "def" "Routine *"
                    (.unary "&" "Routine *"
                      (.index "Routine" (.convert .array "Routine *" defs) (.load vI))))]),
              (.branch
                (.op "||" i
                  (.op "||" i
                    (.op "||" i
                      (.op "||" i
                        (.op "||" i
                          (.op "||" i
                            (.op "||" i
                              (.unary "!" i
                                (.call b callDebit [(.load m), (.convert .integral sz (.num 1 i))]))
                              (.unary "!" i
                                (.call b callRsByte
                                  [(.unary "&" "Reader *" r), (.unary "&" "uint8_t *" arity)])))
                            (.unary "!" i
                              (.call b callRsByte
                                [(.unary "&" "Reader *" r), (.unary "&" "uint8_t *" returns)])))
                          (.op ">" i
                            (.op "+" i
                              (.convert .integral i (.load arity))
                              (.convert .integral i (.load returns)))
                            (.enumVal "RS_REGISTERS")))
                        (.unary "!" i
                          (.call b callRsUleb32
                            [(.unary "&" "Reader *" r), (.unary "&" "uint32_t *" size)])))
                      (.unary "!" i (.load size)))
                    (.unary "!" i
                      (.call b callRsTake
                        [
                          (.unary "&" "Reader *" r),
                          (.convert .integral sz (.load size)),
                          (.unary "&" "RsSpan *" (.arrow "body" "RsSpan" (.load vDef)))])))
                  (.unary "!" i (.call b callScanRoutine [(.load m), (.load vDef)])))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval (.op "=" u (.arrow "arity" u (.load vDef)) (.convert .integral u (.load arity)))),
              (.eval
                (.op "=" u (.arrow "returns" u (.load vDef)) (.convert .integral u (.load returns)))),
              (.eval (.op "=" u (.arrow "first_predictor" u (.load vDef)) (.load slots))),
              (.eval (.update "+=" u u slots (.convert .integral u (.load arity))))])),
        (.declare
          [
            (.initialized "capacity" w32
              (.cast .integral w32
                (.group
                  (.cond sz
                    (.op "<" i
                      (.load physical)
                      (.convert .integral sz (.op "/" i (.enumVal "RS_MAX_WITNESS") (.num 16 i))))
                    (.op "*" sz (.convert .integral sz (.num 16 i)) (.load physical))
                    (.convert .integral sz (.enumVal "RS_MAX_WITNESS"))))))]),
        (.declare
          [
            (.initialized "tape" "ResultTape"
              (.init "ResultTape"
                [
                  (.designator ".bytes"
                    (.convert .bit "uint8_t *"
                      (.call "void *" callMalloc
                        [(.convert .integral "unsigned long" (.load capacity))]))),
                  (.designator ".capacity" (.load capacity)),
                  (.zero w32),
                  (.zero w32)]))]),
        (.branch
          (.unary "!" i (.load (.dot "bytes" "uint8_t *" tape)))
          (.block
            [
              (.eval
                (.op "=" "RsWorkspaceError"
                  (.arrow "error" "RsWorkspaceError" (.load (.arrow "w" "RsWorkspace *" (.load m))))
                  (.convert .integral "RsWorkspaceError" (.enumVal "RS_WORKSPACE_ALLOCATION")))),
              (.ret (.convert .truth b .no))])
          .absent),
        (.declare
          [
            (.initialized "ok" b
              (.call b callRunSchedule
                [
                  (.load m),
                  (.load r),
                  (.convert .noop "const Routine *" (.convert .array "Routine *" defs)),
                  (.load count),
                  (.load slots),
                  (.unary "&" "ResultTape *" tape)]))]),
        (.debug
          (.branch
            (.load ok)
            (.eval (.call "void" callRsDebugExit [(.convert .noop "const Machine *" (.load m))]))
            .absent)),
        (.eval
          (.call "void" callFree [(.convert .bit "void *" (.load (.dot "bytes" "uint8_t *" tape)))])),
        (.ret (.load ok))])⟩

def programs := [
  scanRoutine,
  appendResult,
  earlierResult,
  invokeRoutine,
  runSchedule,
  runRoutines]

end RegScript.RestrictedC.Verifier.Routine
