import RegScript.WalkControl
import RegScript.Verifier.Programs.Admission

namespace RegScript.RestrictedC.Verifier.Walk

private def callCallDequeRoutine : Expr :=
  (.convert .function "_Bool (*)(Machine *, const DequeRoutine *, unsigned int, unsigned int)"
    (.fn "call_deque_routine" "_Bool (Machine *, const DequeRoutine *, unsigned int, unsigned int)"))
private def callChargeRepeat : Expr :=
  (.convert .function "_Bool (*)(Machine *, uint8_t)"
    (.fn "charge_repeat" "_Bool (Machine *, uint8_t)"))
private def callDebit : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
private def callDequeBatch : Expr :=
  (.convert .function "_Bool (*)(Machine *, WalkState *, _Bool)"
    (.fn "deque_batch" "_Bool (Machine *, WalkState *, _Bool)"))
private def callEnterBranch : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, Frame *, uint8_t, uint64_t, uint64_t, _Bool)"
    (.fn "enter_branch" "_Bool (Machine *, Reader *, Frame *, uint8_t, uint64_t, uint64_t, _Bool)"))
private def callEnterRepeat : Expr :=
  (.convert .function "void (*)(Machine *, Reader *, Frame *, uint8_t *, uint8_t, uint8_t, _Bool)"
    (.fn "enter_repeat" "void (Machine *, Reader *, Frame *, uint8_t *, uint8_t, uint8_t, _Bool)"))
private def callMemset : Expr :=
  (.convert .function "void *(*)(void *, int, unsigned long)"
    (.fn "memset" "void *(void *, int, unsigned long)"))
private def callNextRepeat : Expr :=
  (.convert .function "_Bool (*)(Frame *, uint8_t *, Machine *, Reader *)"
    (.fn "next_repeat" "_Bool (Frame *, uint8_t *, Machine *, Reader *)"))
private def callRequiresZeroDestination : Expr :=
  (.convert .function "_Bool (*)(unsigned int)"
    (.fn "requires_zero_destination" "_Bool (unsigned int)"))
private def callRsBaseOp : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "rs_base_op" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
private def callRsByte : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
private def callRsCompact : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint64_t *)"
    (.fn "rs_compact" "_Bool (Reader *, uint64_t *)"))
private def callRsDebugBefore : Expr :=
  (.convert .function "_Bool (*)(const Machine *, _Bool, const uint8_t *)"
    (.fn "rs_debug_before" "_Bool (const Machine *, _Bool, const uint8_t *)"))
private def callRsDebugExit : Expr :=
  (.convert .function "void (*)(const Machine *)" (.fn "rs_debug_exit" "void (const Machine *)"))
private def callRsDequeOp : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "rs_deque_op" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
private def callRsPolicyOp : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "rs_policy_op" "_Bool (Machine *, Reader *, unsigned int, unsigned int)"))
private def callRsReserveTransaction : Expr :=
  (.convert .function "_Bool (*)(uint32_t *, const RsComputeInput *, size_t, uint32_t *)"
    (.fn "rs_reserve_transaction" "_Bool (uint32_t *, const RsComputeInput *, size_t, uint32_t *)"))
private def callRsSource : Expr :=
  (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
    (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)"))
private def callRsTake : Expr :=
  (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
    (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
private def callRsUleb32 : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint32_t *)"
    (.fn "rs_uleb32" "_Bool (Reader *, uint32_t *)"))
private def callRsWorkspaceFinish : Expr :=
  (.convert .function "_Bool (*)(RsWorkspace *)" (.fn "rs_workspace_finish" "_Bool (RsWorkspace *)"))
private def callRsWriteValue : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
    (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
private def callRunDequeProgram : Expr :=
  (.convert .function "_Bool (*)(Machine *, RsSpan)"
    (.fn "run_deque_program" "_Bool (Machine *, RsSpan)"))
private def callRunRoutines : Expr :=
  (.convert .function "_Bool (*)(Machine *, RsSpan, size_t)"
    (.fn "run_routines" "_Bool (Machine *, RsSpan, size_t)"))
private def callScanBase : Expr :=
  (.convert .function "Outcome (*)(Reader *, unsigned int)"
    (.fn "scan_base" "Outcome (Reader *, unsigned int)"))
private def callRsCursor : Expr :=
  (.convert .function "_Bool (*)(Deques *, uint32_t, uint32_t, unsigned int *, uint64_t *)"
    (.fn "rs_cursor" "_Bool (Deques *, uint32_t, uint32_t, unsigned int *, uint64_t *)"))
private def callScanDequeOp : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int)"
    (.fn "scan_deque_op" "_Bool (Machine *, Reader *, unsigned int)"))
private def callScanPolicy : Expr :=
  (.convert .function "Outcome (*)(Reader *, unsigned int)"
    (.fn "scan_policy" "Outcome (Reader *, unsigned int)"))
private def callSkipLiteral : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint64_t)"
    (.fn "skip_literal" "_Bool (Reader *, uint64_t)"))
private def callSkipVector : Expr :=
  (.convert .function "_Bool (*)(Reader *, unsigned int)"
    (.fn "skip_vector" "_Bool (Reader *, unsigned int)"))
private def callStartWalk : Expr :=
  (.convert .function "void (*)(WalkState *, RsSpan)" (.fn "start_walk" "void (WalkState *, RsSpan)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))
private def callVerifyInput : Expr :=
  (.convert .function "_Bool (*)(RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, const uint32_t *, RsResult *)"
    (.fn "verify_input" "_Bool (RsWorkspace *, const RsVerifier *, const RsSpan *, size_t, size_t, const uint32_t *, RsResult *)"))
private def callWalk : Expr :=
  (.convert .function "Outcome (*)(Machine *, RsSpan, _Bool)"
    (.fn "walk" "Outcome (Machine *, RsSpan, _Bool)"))
private def callWalkHeader : Expr :=
  (.convert .function "Outcome (*)(Machine *, _Bool, WalkState *)"
    (.fn "walk_header" "Outcome (Machine *, _Bool, WalkState *)"))
private def callWalkStep : Expr :=
  (.convert .function "Outcome (*)(Machine *, _Bool, WalkState *)"
    (.fn "walk_step" "Outcome (Machine *, _Bool, WalkState *)"))

def skipVector : Program :=
  let r : Expr := (.param "r" "Reader *")
  let vPrefix : Expr := (.param "prefix" u)
  let count : Expr := (.var "count" w8)
  ⟨"skip_vector", b, "static ", [(.named "r" "Reader *"), (.named "prefix" u)],
    (.block
      [
        (.declare [(.named "count" w8)]),
        (.ret
          (.convert .truth b
            (.op "&&" i
              (.op "&&" i
                (.convert .integral i
                  (.call b callRsTake
                    [
                      (.load r),
                      (.convert .integral sz (.load vPrefix)),
                      (.convert .nullPtr "RsSpan *" .null)]))
                (.convert .integral i
                  (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" count)])))
              (.convert .integral i
                (.call b callRsTake
                  [
                    (.load r),
                    (.convert .integral sz (.load count)),
                    (.convert .nullPtr "RsSpan *" .null)])))))])⟩

def scanBase : Program :=
  let op : Expr := (.param "op" u)
  let ok : Expr := (.var "ok" b)
  let r : Expr := (.param "r" "Reader *")
  let selector : Expr := (.var "selector" w8)
  let length : Expr := (.var "length" w8)
  let fixed : Expr := (.var "fixed" "const uint8_t[16]")
  ⟨"scan_base", "Outcome", "static ", [(.named "r" "Reader *"), (.named "op" u)],
    (.block
      [
        (.declare
          [
            (.mk "fixed" "const uint8_t[16]"
              (some
                (.init "const uint8_t[16]"
                  [
                    (.filling
                      [
                        (.zero "const uint8_t"),
                        (.designator "[OP_READ]" (.convert .integral w8 (.num 1 i))),
                        (.zero "const uint8_t"),
                        (.zero "const uint8_t"),
                        (.designator "[OP_SLICE]" (.convert .integral w8 (.num 4 i))),
                        (.designator "[OP_JOIN_BITS]" (.convert .integral w8 (.num 4 i))),
                        (.zero "const uint8_t"),
                        (.zero "const uint8_t"),
                        (.designator "[OP_PATH]" (.convert .integral w8 (.num 5 i))),
                        (.zero "const uint8_t"),
                        (.designator "[OP_DIGITS]" (.convert .integral w8 (.num 4 i))),
                        (.designator "[OP_SUM_ABS]" (.convert .integral w8 (.num 3 i))),
                        (.zero "const uint8_t"),
                        (.zero "const uint8_t"),
                        (.designator "[OP_SIGHASH]" (.convert .integral w8 (.num 1 i)))])]))
              (some "16")
              true)]),
        (.declare [(.named "selector" w8), (.named "length" w8)]),
        (.declare [(.named "ok" b)]),
        (.switch
          (.load op)
          (.block
            [
              (.label
                (.enumVal "OP_HASH")
                (.eval
                  (.op "=" b ok
                    (.call b callSkipVector [(.load r), (.convert .integral u (.num 1 i))])))),
              .stop,
              (.label
                (.enumVal "OP_JOIN")
                (.eval
                  (.op "=" b ok
                    (.call b callSkipVector [(.load r), (.convert .integral u (.num 0 i))])))),
              .stop,
              (.label
                (.enumVal "OP_CHAIN")
                (.eval
                  (.op "=" b ok
                    (.call b callSkipVector [(.load r), (.convert .integral u (.num 4 i))])))),
              .stop,
              (.label
                (.enumVal "OP_VERIFY_EQUAL")
                (.eval
                  (.op "=" b ok
                    (.convert .truth b
                      (.op "&&" i
                        (.convert .integral i
                          (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" selector)]))
                        (.group
                          (.op "||" i
                            (.op "!=" i (.convert .integral i (.load selector)) (.num 255 i))
                            (.group
                              (.op "&&" i
                                (.convert .integral i
                                  (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" length)]))
                                (.convert .integral i
                                  (.call b callRsTake
                                    [
                                      (.load r),
                                      (.convert .integral sz (.load length)),
                                      (.convert .nullPtr "RsSpan *" .null)]))))))))))),
              .stop,
              (.fallback
                (.eval
                  (.op "=" b ok
                    (.convert .truth b
                      (.op "&&" i
                        (.convert .integral i
                          (.convert .unqual w8
                            (.index "const uint8_t"
                              (.convert .array "const uint8_t *" fixed)
                              (.load op))))
                        (.convert .integral i
                          (.call b callRsTake
                            [
                              (.load r),
                              (.convert .integral sz
                                (.convert .unqual w8
                                  (.index "const uint8_t"
                                    (.convert .array "const uint8_t *" fixed)
                                    (.load op)))),
                              (.convert .nullPtr "RsSpan *" .null)]))))))),
              .stop])),
        (.ret
          (.convert .integral "Outcome"
            (.cond i (.convert .integral i (.load ok)) (.enumVal "COMPLETE") (.enumVal "INVALID"))))])⟩

def requiresZeroDestination : Program :=
  let kind : Expr := (.param "kind" u)
  ⟨"requires_zero_destination", b, "static ", [(.named "kind" u)],
    (.block
      [
        (.switch
          (.load kind)
          (.block
            [
              (.label
                (.enumVal "P_IF")
                (.label
                  (.enumVal "P_VERIFY")
                  (.label
                    (.enumVal "P_TOALT")
                    (.label
                      (.enumVal "P_LOADCURVE")
                      (.label
                        (.enumVal "P_ABS_HEIGHT")
                        (.label
                          (.enumVal "P_REL_BLOCKS")
                          (.label
                            (.enumVal "P_ABS_TIME")
                            (.label
                              (.enumVal "P_REL_TIME512")
                              (.label
                                (.enumVal "P_RES1")
                                (.label (.enumVal "P_RES2") (.ret (.convert .truth b .yes)))))))))))),
              (.fallback (.ret (.convert .truth b .no)))]))])⟩

def scanPolicy : Program :=
  let kind : Expr := (.param "kind" u)
  let r : Expr := (.param "r" "Reader *")
  let width : Expr := (.var "width" w8)
  let n : Expr := (.var "n" w64)
  let arity : Expr := (.var "arity" u)
  ⟨"scan_policy", "Outcome", "static ", [(.named "r" "Reader *"), (.named "kind" u)],
    (.block
      [
        (.declare [(.named "n" w64)]),
        (.declare [(.named "width" w8)]),
        (.declare [(.named "arity" u)]),
        (.switch
          (.load kind)
          (.block
            [
              (.label
                (.enumVal "P_LOADCURVE")
                (.branch
                  (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" width)]))
                  (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
                  .absent)),
              (.branch
                (.load width)
                (.ret
                  (.convert .integral "Outcome"
                    (.cond i
                      (.convert .integral i
                        (.call b callRsTake
                          [
                            (.load r),
                            (.convert .integral sz
                              (.op "*" u (.num 6 u) (.convert .integral u (.load width)))),
                            (.convert .nullPtr "RsSpan *" .null)]))
                      (.enumVal "COMPLETE")
                      (.enumVal "INVALID"))))
                .absent),
              (.branch
                (.unary "!" i (.call b callRsCompact [(.load r), (.unary "&" "uint64_t *" n)]))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
                .absent),
              (.ret
                (.convert .integral "Outcome"
                  (.cond i
                    (.op "<=" i (.load n) (.convert .integral w64 (.num 1 i)))
                    (.enumVal "COMPLETE")
                    (.enumVal "SUCCESS_MARKER")))),
              (.label
                (.enumVal "P_CONST")
                (.ret
                  (.convert .integral "Outcome"
                    (.cond i
                      (.op "&&" i
                        (.convert .integral i
                          (.call b callRsCompact [(.load r), (.unary "&" "uint64_t *" n)]))
                        (.convert .integral i (.call b callSkipLiteral [(.load r), (.load n)])))
                      (.enumVal "COMPLETE")
                      (.enumVal "INVALID"))))),
              (.label
                (.enumVal "P_ARG")
                (.label
                  (.enumVal "P_DEPTH")
                  (.label
                    (.enumVal "P_FROMALT")
                    (.label
                      (.enumVal "P_LOAD32")
                      (.label
                        (.enumVal "P_LOADCOMPACT")
                        (.eval (.op "=" u arity (.convert .integral u (.num 0 i))))))))),
              .stop,
              (.label
                (.enumVal "P_TRUTH")
                (.label
                  (.enumVal "P_NOT")
                  (.label
                    (.enumVal "P_SIZE")
                    (.label
                      (.enumVal "P_RIPEMD160")
                      (.label
                        (.enumVal "P_SHA1")
                        (.label
                          (.enumVal "P_HASH256")
                          (.label
                            (.enumVal "P_HASH160")
                            (.label
                              (.enumVal "P_VERIFY")
                              (.label
                                (.enumVal "P_MOVE")
                                (.label
                                  (.enumVal "P_PEEK")
                                  (.label
                                    (.enumVal "P_TAKE")
                                    (.label
                                      (.enumVal "P_TOALT")
                                      (.label
                                        (.enumVal "P_ABS_HEIGHT")
                                        (.label
                                          (.enumVal "P_REL_BLOCKS")
                                          (.label
                                            (.enumVal "P_ABS_TIME")
                                            (.label
                                              (.enumVal "P_REL_TIME512")
                                              (.label
                                                (.enumVal "P_RES1")
                                                (.label
                                                  (.enumVal "P_RES2")
                                                  (.label
                                                    (.enumVal "P_INVERT")
                                                    (.label
                                                      (.enumVal "P_BYTEREV")
                                                      (.label
                                                        (.enumVal "P_PACKCOMPACT")
                                                        (.eval
                                                          (.op "=" u arity
                                                            (.convert .integral u (.num 1 i))))))))))))))))))))))))),
              .stop,
              (.label
                (.enumVal "P_EQUAL")
                (.label
                  (.enumVal "P_ADD")
                  (.label
                    (.enumVal "P_SUB")
                    (.label
                      (.enumVal "P_NUMEQUAL")
                      (.label
                        (.enumVal "P_LT")
                        (.label
                          (.enumVal "P_BOOLAND")
                          (.label
                            (.enumVal "P_BOOLOR")
                            (.label
                              (.enumVal "P_XOR")
                              (.label
                                (.enumVal "P_OR")
                                (.label
                                  (.enumVal "P_AND")
                                  (.label
                                    (.enumVal "P_PACK")
                                    (.label
                                      (.enumVal "P_UNPACK")
                                      (.eval (.op "=" u arity (.convert .integral u (.num 2 i)))))))))))))))),
              .stop,
              (.label
                (.enumVal "P_BIP340SCHNORR")
                (.label
                  (.enumVal "P_MUL")
                  (.eval (.op "=" u arity (.convert .integral u (.num 3 i)))))),
              .stop,
              (.fallback (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))))])),
        (.ret
          (.convert .integral "Outcome"
            (.cond i
              (.convert .integral i
                (.call b callRsTake
                  [
                    (.load r),
                    (.convert .integral sz (.load arity)),
                    (.convert .nullPtr "RsSpan *" .null)]))
              (.enumVal "COMPLETE")
              (.enumVal "INVALID"))))])⟩

def enterRepeat : Program :=
  let r : Expr := (.param "r" "Reader *")
  let length : Expr := (.param "length" w8)
  let f : Expr := (.param "f" "Frame *")
  let vEnd : Expr := (.var "end" w32)
  let m : Expr := (.param "m" "Machine *")
  let scan : Expr := (.param "scan" b)
  let lastOrdinal : Expr := (.param "last_ordinal" w8)
  let ordinal : Expr := (.param "ordinal" "uint8_t *")
  ⟨"enter_repeat", "void", "static ", [
      (.named "m" "Machine *"),
      (.named "r" "Reader *"),
      (.named "f" "Frame *"),
      (.named "ordinal" "uint8_t *"),
      (.named "last_ordinal" w8),
      (.named "length" w8),
      (.named "scan" b)],
    (.block
      [
        (.declare
          [
            (.initialized "end" w32
              (.cast .integral w32
                (.group
                  (.op "+" sz
                    (.load (.arrow "pos" sz (.load r)))
                    (.convert .integral sz (.load length))))))]),
        (.eval
          (.op "=" "Frame"
            (.unary "*" "Frame" (.load f))
            (.load
              (.literal "Frame"
                (.init "Frame"
                  [
                    (.designator ".parent_end"
                      (.cast .integral w32
                        (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))))),
                    (.designator ".resume" (.load vEnd)),
                    (.designator ".outer_ordinal" (.load (.arrow "ordinal" w8 (.load m)))),
                    (.designator ".repeat_len" (.load length)),
                    (.designator ".visits_left"
                      (.convert .integral w16
                        (.cond i
                          (.convert .integral i (.load scan))
                          (.num 1 i)
                          (.op "+" i
                            (.convert .integral i (.cast .integral w16 (.load lastOrdinal)))
                            (.num 1 i)))))]))))),
        (.branch
          (.unary "!" i (.load scan))
          (.block
            [
              (.eval (.op "=" w8 (.unary "*" w8 (.load ordinal)) (.convert .integral w8 (.num 0 i)))),
              (.eval (.op "=" b (.arrow "in_loop" b (.load m)) (.convert .truth b .yes))),
              (.eval (.op "=" w8 (.arrow "ordinal" w8 (.load m)) (.convert .integral w8 (.num 0 i))))])
          .absent),
        (.eval
          (.op "=" sz
            (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))
            (.convert .integral sz (.load vEnd))))])⟩

def enterBranch : Program :=
  let yesSize : Expr := (.param "yes_size" w64)
  let r : Expr := (.param "r" "Reader *")
  let noSize : Expr := (.param "no_size" w64)
  let split : Expr := (.var "split" w32)
  let scan : Expr := (.param "scan" b)
  let m : Expr := (.param "m" "Machine *")
  let selector : Expr := (.param "selector" w8)
  let condition : Expr := (.var "condition" "RsSpan")
  let idx : Expr := .var "i" sz
  let enterTrue : Expr := (.var "enter_true" b)
  let f : Expr := (.param "f" "Frame *")
  let resume : Expr := (.var "resume" w32)
  ⟨"enter_branch", b, "static ", [
      (.named "m" "Machine *"),
      (.named "r" "Reader *"),
      (.named "f" "Frame *"),
      (.named "selector" w8),
      (.named "yes_size" w64),
      (.named "no_size" w64),
      (.named "scan" b)],
    (.block
      [
        (.branch
          (.op ">" i
            (.load yesSize)
            (.convert .integral w64
              (.op "-" sz
                (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r))))
                (.load (.arrow "pos" sz (.load r))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "split" w32
              (.cast .integral w32
                (.group
                  (.op "+" w64
                    (.convert .integral w64 (.load (.arrow "pos" sz (.load r))))
                    (.load yesSize)))))]),
        (.branch
          (.op ">" i
            (.load noSize)
            (.convert .integral w64
              (.op "-" sz
                (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r))))
                (.convert .integral sz (.load split)))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "resume" w32
              (.cast .integral w32
                (.group (.op "+" w64 (.convert .integral w64 (.load split)) (.load noSize)))))]),
        (.declare [(.initialized "enter_true" b (.convert .truth b .yes))]),
        (.branch
          (.unary "!" i (.load scan))
          (.block
            [
              (.declare [(.named "condition" "RsSpan")]),
              (.branch
                (.unary "!" i
                  (.call b callRsSource
                    [(.load m), (.load selector), (.unary "&" "RsSpan *" condition)]))
                (.ret (.convert .truth b .no))
                .absent),
              .branch (.load (.arrow "deques" "Deques *" (.load m)))
                (.block
                  [
                    .branch
                      (.op "&&" i
                        (.group
                          (.op "||" i
                            (.op "<" i (.convert .integral i (.load selector)) (.num 15 i))
                            (.op ">=" i (.convert .integral i (.load selector)) (.hex 0x40 i))))
                        (.op "!=" i (.load (.dot "len" sz condition))
                          (.convert .integral sz (.num 8 i))))
                      (.ret (.convert .truth b .no)) .absent,
                    .eval (.op "=" b enterTrue (.convert .truth b .no)),
                    .branch
                      (.op "||" i (.op "<" i (.convert .integral i (.load selector)) (.hex 0x20 i))
                        (.op ">=" i (.convert .integral i (.load selector)) (.hex 0x30 i)))
                      (.block
                        [
                          .forLoop
                            (.declare [.initialized "i" sz (.convert .integral sz (.num 0 i))])
                            (.op "<" i (.load idx) (.load (.dot "len" sz condition)))
                            (.unary "++" sz idx)
                            (.eval
                              (.update "|=" b i enterTrue
                                (.op "!=" i
                                    (.convert .integral i
                                      (.convert .unqual w8
                                        (.index "const uint8_t"
                                          (.load (.dot "data" "const uint8_t *" condition))
                                          (.load idx))))
                                    (.num 0 i))))]) .absent])
                (.branch
                  (.unary "!" i (.load (.dot "len" sz condition)))
                  (.eval (.op "=" b enterTrue (.convert .truth b .no)))
                  (.branch
                    (.op "||" i
                      (.op "!=" i (.load (.dot "len" sz condition)) (.convert .integral sz (.num 1 i)))
                      (.op "!=" i
                        (.convert .integral i
                          (.convert .unqual w8
                            (.index "const uint8_t"
                              (.load (.dot "data" "const uint8_t *" condition))
                              (.num 0 i))))
                        (.num 1 i)))
                    (.ret (.convert .truth b .no))
                    .absent))])
          .absent),
        (.eval
          (.op "=" "Frame"
            (.unary "*" "Frame" (.load f))
            (.load
              (.literal "Frame"
                (.init "Frame"
                  [
                    (.designator ".parent_end"
                      (.cast .integral w32
                        (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))))),
                    (.designator ".resume" (.load resume)),
                    (.zero w8),
                    (.zero w8),
                    (.zero w16)]))))),
        (.branch
          (.unary "!" i (.load enterTrue))
          (.eval (.op "=" sz (.arrow "pos" sz (.load r)) (.convert .integral sz (.load split))))
          .absent),
        (.eval
          (.op "=" sz
            (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))
            (.convert .integral sz
              (.cond w32 (.convert .integral i (.load enterTrue)) (.load split) (.load resume))))),
        (.ret (.convert .truth b .yes))])⟩

def nextRepeat : Program :=
  let f : Expr := (.param "f" "Frame *")
  let m : Expr := (.param "m" "Machine *")
  let ordinal : Expr := (.param "ordinal" "uint8_t *")
  let r : Expr := (.param "r" "Reader *")
  ⟨"next_repeat", b, "static ", [
      (.named "f" "Frame *"),
      (.named "ordinal" "uint8_t *"),
      (.named "m" "Machine *"),
      (.named "r" "Reader *")],
    (.block
      [
        (.branch
          (.unary "!" i (.unary "--" w16 (.arrow "visits_left" w16 (.load f))))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval
          (.op "=" w8
            (.arrow "ordinal" w8 (.load m))
            (.unary "++" w8 (.unary "*" w8 (.load ordinal))))),
        (.eval
          (.op "=" sz
            (.arrow "pos" sz (.load r))
            (.convert .integral sz
              (.op "-" w32
                (.load (.arrow "resume" w32 (.load f)))
                (.convert .integral w32 (.load (.arrow "repeat_len" w8 (.load f)))))))),
        (.ret (.convert .truth b .yes))])⟩

def scanDequeOp : Program :=
  let kind : Expr := (.param "kind" u)
  let r : Expr := (.param "r" "Reader *")
  let bank : Expr := (.var "bank" w8)
  let age : Expr := (.var "age" w8)
  let selector : Expr := (.var "selector" w32)
  let distance : Expr := (.var "distance" w32)
  let m : Expr := (.param "m" "Machine *")
  let bound : Expr := (.var "bound" u)
  ⟨"scan_deque_op", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "kind" u)],
    (.block
      [
        (.declare
          [
            (.initialized "bank" w8
              (.convert .integral w8 (.op "&" u (.load kind) (.convert .integral u (.num 15 i)))))]),
        (.branch
          (.op "&&" i
            (.op ">=" i (.load kind) (.convert .integral u (.hex 0xa0 i)))
            (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" bank)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "&&" i
            (.op "&&" i
              (.op "!=" i
                (.group (.op ">>" u (.load kind) (.num 4 i)))
                (.convert .integral u (.num 4 i)))
              (.op "!=" i (.load kind) (.convert .integral u (.hex 0xa0 i))))
            (.op "!=" i (.load kind) (.convert .integral u (.hex 0xa6 i))))
          (.ret (.convert .truth b .yes))
          .absent),
        (.declare [(.named "age" w8)]),
        (.declare [(.named "distance" w32)]),
        (.branch
          (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" age)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op "&&" i
            (.op ">=" i (.convert .integral i (.load age)) (.hex 0xf0 i))
            (.op "<=" i (.convert .integral i (.load age)) (.hex 0xf7 i)))
          (.ret
            (.call b callRsTake
              [(.load r), (.convert .integral sz (.num 1 i)), (.convert .nullPtr "RsSpan *" .null)]))
          .absent),
        (.branch
          (.op "==" i (.convert .integral i (.load age)) (.hex 0xf8 i))
          (.block
            [
              (.declare [(.named "bound" u)]),
              (.declare [(.named "selector" w32)]),
              (.ret
                (.convert .truth b
                  (.op "&&" i
                    (.op "&&" i
                      (.op "&&" i
                        (.convert .integral i
                          (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" selector)]))
                        (.convert .integral i
                          (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" distance)])))
                      (.convert .integral i
                        (.call b callRsCursor
                          [
                            (.load (.arrow "deques" "Deques *" (.load m))),
                            (.load selector),
                            (.load distance),
                            (.unary "&" "unsigned int *" bound),
                            (.convert .nullPtr "uint64_t *" .null)])))
                    (.op "==" i (.load bound) (.convert .integral u (.load bank))))))])
          .absent),
        (.ret
          (.convert .truth b
            (.op "||" i
              (.op "!=" i (.convert .integral i (.load age)) (.hex 0xff i))
              (.convert .integral i
                (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" distance)])))))])⟩

private def callRsSliceFields : Expr :=
  .convert .function "_Bool (*)(Reader *, unsigned int, RsSlice *)"
    (.fn "rs_slice_fields" "_Bool (Reader *, unsigned int, RsSlice *)")

private def callRsPackedSlice : Expr :=
  .convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "rs_packed_slice" "_Bool (Machine *, Reader *, unsigned int, unsigned int)")

private def callRsPackedProduct : Expr :=
  .convert .function "_Bool (*)(Machine *, Reader *, unsigned int, unsigned int)"
    (.fn "rs_packed_product" "_Bool (Machine *, Reader *, unsigned int, unsigned int)")

private def callPackedConstant : Expr :=
  .convert .function "Outcome (*)(Machine *, Reader *, unsigned int, _Bool)"
    (.fn "packed_constant" "Outcome (Machine *, Reader *, unsigned int, _Bool)")

private def callPackedControl : Expr :=
  .convert .function "Outcome (*)(Machine *, WalkState *, unsigned int, _Bool)"
    (.fn "packed_control" "Outcome (Machine *, WalkState *, unsigned int, _Bool)")

private def callPackedPolicy : Expr :=
  .convert .function "Outcome (*)(Machine *, Reader *, unsigned int, _Bool)"
    (.fn "packed_policy" "Outcome (Machine *, Reader *, unsigned int, _Bool)")

private def callRsHashFields : Expr :=
  .convert .function "_Bool (*)(Reader *, uint8_t *, uint8_t *)"
    (.fn "rs_hash_fields" "_Bool (Reader *, uint8_t *, uint8_t *)")

private def callRsEqualityField : Expr :=
  .convert .function "_Bool (*)(Reader *, uint8_t *, RsSpan *)"
    (.fn "rs_equality_field" "_Bool (Reader *, uint8_t *, RsSpan *)")

private def callPackedInstruction : Expr :=
  .convert .function "Outcome (*)(Machine *, WalkState *, uint8_t, _Bool)"
    (.fn "packed_instruction" "Outcome (Machine *, WalkState *, uint8_t, _Bool)")

def packedPolicy : Program :=
  let r : Expr := .param "r" "Reader *"
  let kind : Expr := .var "kind" w8
  let scan : Expr := .param "scan" b
  let slice : Expr := .var "slice" "RsSlice"
  let m : Expr := .param "m" "Machine *"
  let dst : Expr := .param "dst" u
  ⟨"packed_policy", "Outcome", "static ", [.named "m" "Machine *", .named "r" "Reader *", .named "dst" u, .named "scan" b],
    .block
      [
        .declare [.named "kind" w8],
        .branch (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" kind]))
          (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
        .branch
          (.op "||" i
            (.op "||" i (.op "==" i (.convert .integral i (.load kind)) (.num 0 i))
              (.op "==" i (.convert .integral i (.load kind)) (.hex 0x16 i)))
            (.op "==" i (.convert .integral i (.load kind)) (.hex 0x17 i)))
          (.block
            [
              .declare [.named "slice" "RsSlice"],
              .ret
                (.convert .integral "Outcome"
                  (.cond i
                    (.group (.cond i (.convert .integral i (.load scan))
                      (.convert .integral i
                        (.call b callRsSliceFields
                          [.load r, .convert .integral u (.load kind), .unary "&" "RsSlice *" slice]))
                      (.convert .integral i
                        (.call b callRsPackedSlice
                          [.load m, .load r, .convert .integral u (.load kind), .load dst]))))
                    (.enumVal "COMPLETE") (.enumVal "INVALID")))]) .absent,
        .branch
          (.op "||" i (.op "==" i (.convert .integral i (.load kind)) (.hex 0xc i))
            (.group
              (.op "&&" i (.op ">=" i (.convert .integral i (.load kind)) (.hex 0xb0 i))
                (.op "<=" i (.convert .integral i (.load kind)) (.hex 0xbf i)))))
          (.ret
            (.convert .integral "Outcome"
              (.cond i
                (.group (.cond i (.convert .integral i (.load scan))
                  (.convert .integral i
                    (.call b callRsTake
                      [
                        .load r,
                        .convert .integral sz
                          (.cond i (.op "==" i (.convert .integral i (.load kind)) (.hex 0xc i))
                            (.num 5 i) (.num 2 i)),
                        .convert .nullPtr "RsSpan *" .null]))
                  (.convert .integral i
                    (.call b callRsPackedProduct
                      [.load m, .load r, .convert .integral u (.load kind), .load dst]))))
                (.enumVal "COMPLETE") (.enumVal "INVALID")))) .absent,
        .branch
          (.op "&&" i (.op ">=" i (.convert .integral i (.load kind)) (.hex 0x40 i))
            (.op "<=" i (.convert .integral i (.load kind)) (.hex 0xa6 i)))
          (.block
            [
              .branch (.op "==" i (.load dst) (.convert .integral u (.enumVal "RS_REGISTERS")))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .ret
                (.convert .integral "Outcome"
                  (.cond i
                    (.group (.cond i (.convert .integral i (.load scan))
                      (.convert .integral i
                        (.call b callScanDequeOp [.load m, .load r, .convert .integral u (.load kind)]))
                      (.convert .integral i
                        (.call b callRsDequeOp
                          [.load m, .load r, .convert .integral u (.load kind), .load dst]))))
                    (.enumVal "COMPLETE") (.enumVal "INVALID")))]) .absent,
        .branch
          (.op "||" i
            (.op "||" i
              (.op "||" i (.op "==" i (.convert .integral i (.load kind)) (.num 3 i))
                (.group
                  (.op "&&" i (.op ">=" i (.convert .integral i (.load kind)) (.hex 0xd i))
                    (.op "<=" i (.convert .integral i (.load kind)) (.hex 0x14 i)))))
              (.group
                (.op "&&" i (.op ">=" i (.convert .integral i (.load kind)) (.hex 0x18 i))
                  (.op "<=" i (.convert .integral i (.load kind)) (.hex 0x23 i)))))
            (.op ">=" i (.convert .integral i (.load kind)) (.hex 0x2f i)))
          (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,
        .branch (.load scan)
          (.ret (.call "Outcome" callScanPolicy [.load r, .convert .integral u (.load kind)]))
          .absent,
        .ret
          (.convert .integral "Outcome"
            (.cond i
              (.convert .integral i
                (.call b callRsPolicyOp
                  [.load m, .load r, .convert .integral u (.load kind), .load dst]))
              (.enumVal "COMPLETE") (.enumVal "INVALID")))]⟩

/-- In SPECSTR order, six tag hashes followed by the raw SLH-DSA prefix. -/
private def stringBytes : List (List Nat) :=
  [[0xae, 0xea, 0x8f, 0xdc, 0x42, 0x08, 0x98, 0x31,
    0x05, 0x73, 0x4b, 0x58, 0x08, 0x1d, 0x1e, 0x26,
    0x38, 0xd3, 0x5f, 0x1c, 0xb5, 0x40, 0x08, 0xd4,
    0xd3, 0x57, 0xca, 0x03, 0xbe, 0x78, 0xe9, 0xee],
   [0x19, 0x41, 0xa1, 0xf2, 0xe5, 0x6e, 0xb9, 0x5f,
    0xa2, 0xa9, 0xf1, 0x94, 0xbe, 0x5c, 0x01, 0xf7,
    0x21, 0x6f, 0x33, 0xed, 0x82, 0xb0, 0x91, 0x46,
    0x34, 0x90, 0xd0, 0x5b, 0xf5, 0x16, 0xa0, 0x15],
   [0xf4, 0x0a, 0x48, 0xdf, 0x4b, 0x2a, 0x70, 0xc8,
    0xb4, 0x92, 0x4b, 0xf2, 0x65, 0x46, 0x61, 0xed,
    0x3d, 0x95, 0xfd, 0x66, 0xa3, 0x13, 0xeb, 0x87,
    0x23, 0x75, 0x97, 0xc6, 0x28, 0xe4, 0xa0, 0x31],
   [0xe8, 0x0f, 0xe1, 0x63, 0x9c, 0x9c, 0xa0, 0x50,
    0xe3, 0xaf, 0x1b, 0x39, 0xc1, 0x43, 0xc6, 0x3e,
    0x42, 0x9c, 0xbc, 0xeb, 0x15, 0xd9, 0x40, 0xfb,
    0xb5, 0xc5, 0xa1, 0xf4, 0xaf, 0x57, 0xc5, 0xe9],
   [0x7b, 0xb5, 0x2d, 0x7a, 0x9f, 0xef, 0x58, 0x32,
    0x3e, 0xb1, 0xbf, 0x7a, 0x40, 0x7d, 0xb3, 0x82,
    0xd2, 0xf3, 0xf2, 0xd8, 0x1b, 0xb1, 0x22, 0x4f,
    0x49, 0xfe, 0x51, 0x8f, 0x6d, 0x48, 0xd3, 0x7c],
   [0x7a, 0xcd, 0x81, 0xac, 0x18, 0xe2, 0x23, 0xca,
    0x8d, 0x38, 0xb0, 0x29, 0x25, 0x07, 0xa7, 0x37,
    0x41, 0x16, 0x4a, 0x87, 0x7c, 0x25, 0x72, 0xa8,
    0xfd, 0x35, 0x8e, 0x77, 0xd0, 0xed, 0x0e, 0x06],
   [0x00, 0x1e, 0x42, 0x69, 0x74, 0x63, 0x6f, 0x69,
    0x6e, 0x2f, 0x50, 0x32, 0x4d, 0x52, 0x2f, 0x53,
    0x4c, 0x48, 0x2d, 0x44, 0x53, 0x41, 0x2d, 0x53,
    0x48, 0x41, 0x32, 0x2d, 0x31, 0x32, 0x38, 0x73]]

private def stringTable : Binding :=
  let row := fun bytes => Expr.init "const uint8_t[32]"
    (List.map (fun byte => .convert .integral w8 (.hex byte i)) bytes)
  ⟨"strings", "const uint8_t[7][32]",
    some (.init "const uint8_t[7][32]" (stringBytes.map row)), some "7][32", true⟩

private def effectTable : Binding :=
  let unused := Expr.zero "const uint8_t"
  let effect := fun index name => Expr.designator s!"[{index}]" (.convert .integral w8 (.enumVal name))
  ⟨"effects", "const uint8_t[16]", some (.init "const uint8_t[16]" [.filling [
    unused, unused, unused, effect 2 "P_VERIFY", unused, unused, effect 5 "P_LOADCURVE",
    effect 6 "P_ABS_HEIGHT", effect 7 "P_REL_BLOCKS", effect 8 "P_ABS_TIME",
    effect 9 "P_REL_TIME512", effect 10 "P_RES1", effect 11 "P_RES2"]]), some "16", true⟩

def packedConstant : Program :=
  let r : Expr := .param "r" "Reader *"
  let scan : Expr := .param "scan" b
  let m : Expr := .param "m" "Machine *"
  let dst : Expr := .param "dst" u
  let id : Expr := .var "id" w64
  let strings : Expr := .var "strings" "const uint8_t[7][32]"
  ⟨"packed_constant", "Outcome", "static ", [.named "m" "Machine *", .named "r" "Reader *", .named "dst" u, .named "scan" b],
    .block
      [
        .branch
          (.op "==" i (.load (.arrow "pos" sz (.load r)))
            (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))))
          (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
        .branch
          (.op "!=" i
            (.convert .integral i
              (.convert .unqual w8
                (.index "const uint8_t"
                  (.load (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" (.load r))))
                  (.load (.arrow "pos" sz (.load r)))))) (.num 255 i))
          (.block
            [
              .branch (.load scan)
                (.ret
                  (.call "Outcome" callScanPolicy
                    [.load r, .convert .integral u (.enumVal "P_CONST")])) .absent,
              .ret
                (.convert .integral "Outcome"
                  (.cond i
                    (.convert .integral i
                      (.call b callRsPolicyOp
                        [.load m, .load r, .convert .integral u (.enumVal "P_CONST"), .load dst]))
                    (.enumVal "COMPLETE") (.enumVal "INVALID")))]) .absent,
        .eval (.unary "++" sz (.arrow "pos" sz (.load r))),
        .declare [.named "id" w64],
        .branch (.unary "!" i (.call b callRsCompact [.load r, .unary "&" "uint64_t *" id]))
          (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
        .branch (.op ">" i (.load id) (.convert .integral w64 (.num (stringBytes.length - 1) i)))
          (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,
        .branch (.load scan) (.ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))) .absent,
        .declare [stringTable],
        .ret
          (.convert .integral "Outcome"
            (.cond i
              (.op "&&" i
                (.convert .integral i
                  (.call b callDebit [.load m, .convert .integral sz (.num 4 i)]))
                (.convert .integral i
                  (.call b callRsWriteValue
                    [
                      .load m,
                      .load dst,
                      .load
                        (.literal "RsSpan"
                          (.init "RsSpan"
                            [
                              .convert .array "const uint8_t *"
                                (.index "const uint8_t[32]"
                                  (.convert .array "const uint8_t (*)[32]" strings)
                                  (.load id)),
                              .convert .integral sz (.num 32 i)]))])))
              (.enumVal "COMPLETE") (.enumVal "INVALID")))]⟩

def packedControl : Program :=
  let s : Expr := .param "s" "WalkState *"
  let header : Expr := .param "header" u
  let r : Expr := .var "r" "Reader *"
  let selector : Expr := .var "selector" w8
  let yesSize : Expr := .var "yes" w64
  let noSize : Expr := .var "no" w64
  let m : Expr := .param "m" "Machine *"
  let scan : Expr := .param "scan" b
  let id : Expr := .var "id" w8
  let effects : Expr := .var "effects" "const uint8_t[16]"
  let kind : Expr := .var "kind" u
  ⟨"packed_control", "Outcome", "static ", [.named "m" "Machine *", .named "s" "WalkState *", .named "header" u, .named "scan" b],
    .block
      [
        .declare
          [.initialized "r" "Reader *" (.unary "&" "Reader *" (.arrow "reader" "Reader" (.load s)))],
        .branch (.op "==" i (.load header) (.convert .integral u (.hex 0x53 i)))
          (.block
            [
              .declare [.named "selector" w8],
              .declare [.named "yes" w64, .named "no" w64],
              .branch
                (.op "||" i
                  (.op "||" i
                    (.op "||" i
                      (.op "||" i
                        (.op ">=" i
                          (.group
                            (.op "-" u (.load (.arrow "depth" u (.load s)))
                              (.load (.arrow "loops" u (.load s)))))
                          (.convert .integral u (.enumVal "MAX_IF")))
                        (.unary "!" i
                          (.call b callRsByte [.load r, .unary "&" "uint8_t *" selector])))
                      (.unary "!" i (.call b callRsCompact [.load r, .unary "&" "uint64_t *" yesSize])))
                    (.unary "!" i (.call b callRsCompact [.load r, .unary "&" "uint64_t *" noSize])))
                  (.unary "!" i
                    (.call b callEnterBranch
                      [
                        .load m,
                        .load r,
                        .unary "&" "Frame *"
                          (.index "Frame"
                            (.convert .array "Frame *" (.arrow "frames" "Frame[36]" (.load s)))
                            (.load (.arrow "depth" u (.load s)))),
                        .load selector,
                        .load yesSize,
                        .load noSize,
                        .load scan])))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .eval (.unary "++" u (.arrow "depth" u (.load s))),
              .ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))]) .absent,
        .branch (.op "==" i (.load header) (.convert .integral u (.hex 0x5c i)))
          (.block
            [
              .declare [.named "id" w8],
              .branch
                (.op "||" i
                  (.op "||" i (.convert .integral i (.load (.arrow "definition" b (.load s))))
                    (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" id])))
                  (.op ">=" i (.convert .integral u (.load id))
                    (.load (.arrow "routine_count" u (.load (.arrow "deques" "Deques *" (.load m)))))))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .ret
                (.convert .integral "Outcome"
                  (.cond i
                    (.op "||" i (.convert .integral i (.load scan))
                      (.convert .integral i
                        (.call b callCallDequeRoutine
                          [
                            .load m,
                            .unary "&" "const DequeRoutine *"
                              (.index "const DequeRoutine"
                                (.load
                                  (.arrow "routines" "const DequeRoutine *"
                                    (.load (.arrow "deques" "Deques *" (.load m)))))
                                (.load id)),
                            .load (.arrow "depth" u (.load s)),
                            .load (.arrow "loops" u (.load s))])))
                    (.enumVal "COMPLETE") (.enumVal "INVALID")))]) .absent,
        .branch (.op "==" i (.load header) (.convert .integral u (.hex 0x5d i)))
          (.ret
            (.convert .integral "Outcome"
              (.cond i
                (.op "&&" i
                  (.op "&&" i (.unary "!" i (.load (.arrow "definition" b (.load s))))
                    (.op "<" i (.load (.arrow "loops" u (.load s)))
                      (.convert .integral u (.enumVal "MAX_REPEAT"))))
                  (.convert .integral i (.call b callDequeBatch [.load m, .load s, .load scan])))
                (.enumVal "COMPLETE") (.enumVal "INVALID")))) .absent,
        .declare [effectTable],
        .declare
          [
            .initialized "kind" u
              (.convert .integral u
                (.convert .unqual w8
                  (.index "const uint8_t" (.convert .array "const uint8_t *" effects)
                    (.op "&" u (.load header) (.convert .integral u (.num 15 i))))))],
        .branch (.unary "!" i (.load kind))
          (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,
        .branch (.load scan) (.ret (.call "Outcome" callScanPolicy [.load r, .load kind])) .absent,
        .ret
          (.convert .integral "Outcome"
            (.cond i
              (.convert .integral i
                (.call b callRsPolicyOp
                  [.load m, .load r, .load kind, .convert .integral u (.num 0 i)]))
              (.enumVal "COMPLETE") (.enumVal "INVALID")))]⟩

def packedInstruction : Program :=
  let s : Expr := .param "s" "WalkState *"
  let header : Expr := .param "header" w8
  let op : Expr := .var "op" u
  let m : Expr := .param "m" "Machine *"
  let r : Expr := .var "r" "Reader *"
  let dst : Expr := .var "dst" u
  let scan : Expr := .param "scan" b
  let fieldVar : Expr := .var "field" w8
  let count : Expr := .var "count" w8
  let slice : Expr := .var "slice" "RsSlice"
  ⟨"packed_instruction", "Outcome", "static ", [.named "m" "Machine *", .named "s" "WalkState *", .named "header" w8, .named "scan" b],
    .block
      [
        .declare
          [.initialized "r" "Reader *" (.unary "&" "Reader *" (.arrow "reader" "Reader" (.load s)))],
        .declare
          [
            .initialized "op" u
              (.convert .integral u (.op ">>" i (.convert .integral i (.load header)) (.num 4 i))),
            .initialized "dst" u
              (.convert .integral u (.op "&" i (.convert .integral i (.load header)) (.num 15 i)))],
        .branch
          (.op "||" i
            (.op "||" i (.op "==" i (.load op) (.convert .integral u (.num 8 i)))
              (.op "==" i (.load op) (.convert .integral u (.num 15 i))))
            (.op "==" i (.convert .integral i (.load header)) (.hex 0xcf i)))
          (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,
        .branch (.op "==" i (.load op) (.convert .integral u (.num 2 i)))
          (.ret (.call "Outcome" callPackedConstant [.load m, .load r, .load dst, .load scan]))
          .absent,
        .branch (.op "==" i (.load op) (.convert .integral u (.enumVal "OP_REPEAT")))
          (.ret
            (.call "Outcome" callPackedControl
              [.load m, .load s, .convert .integral u (.load header), .load scan])) .absent,
        .branch (.op "==" i (.load op) (.convert .integral u (.enumVal "OP_POLICY")))
          (.ret (.call "Outcome" callPackedPolicy [.load m, .load r, .load dst, .load scan]))
          .absent,
        .branch (.unary "!" i (.load scan))
          (.ret
            (.convert .integral "Outcome"
              (.cond i
                (.convert .integral i (.call b callRsBaseOp [.load m, .load r, .load op, .load dst]))
                (.enumVal "COMPLETE") (.enumVal "INVALID")))) .absent,
        .declare [.named "field" w8, .named "count" w8],
        .declare [.named "slice" "RsSlice"],
        .switch (.load op)
          (.block
            [
              .label (.enumVal "OP_HASH")
                (.ret
                  (.convert .integral "Outcome"
                    (.cond i
                      (.op "&&" i
                        (.convert .integral i
                          (.call b callRsHashFields
                            [.load r, .unary "&" "uint8_t *" fieldVar, .unary "&" "uint8_t *" count]))
                        (.convert .integral i
                          (.call b callRsTake
                            [
                              .load r,
                              .convert .integral sz (.load count),
                              .convert .nullPtr "RsSpan *" .null])))
                      (.enumVal "COMPLETE") (.enumVal "INVALID")))),
              .label (.enumVal "OP_SLICE")
                (.ret
                  (.convert .integral "Outcome"
                    (.cond i
                      (.convert .integral i
                        (.call b callRsSliceFields
                          [
                            .load r,
                            .convert .integral u (.enumVal "RS_SLICE_SHORT"),
                            .unary "&" "RsSlice *" slice]))
                      (.enumVal "COMPLETE") (.enumVal "INVALID")))),
              .label (.enumVal "OP_DIGITS")
                (.ret
                  (.convert .integral "Outcome"
                    (.cond i
                      (.convert .integral i
                        (.call b callRsTake
                          [
                            .load r,
                            .convert .integral sz (.num 3 i),
                            .convert .nullPtr "RsSpan *" .null]))
                      (.enumVal "COMPLETE") (.enumVal "INVALID")))),
              .label (.enumVal "OP_SUM_ABS")
                (.branch
                  (.op "||" i
                    (.unary "!" i
                      (.call b callRsTake
                        [
                          .load r,
                          .convert .integral sz (.num 2 i),
                          .convert .nullPtr "RsSpan *" .null]))
                    (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" fieldVar])))
                  (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent),
              .ret
                (.convert .integral "Outcome"
                  (.cond i
                    (.op "<" i
                      (.group
                        (.op "&" i
                          (.group (.op ">>" i (.convert .integral i (.load fieldVar)) (.num 3 i)))
                          (.num 15 i))) (.num 6 i)) (.enumVal "COMPLETE")
                    (.enumVal "SUCCESS_MARKER"))),
              .label (.enumVal "OP_VERIFY_EQUAL")
                (.ret
                  (.convert .integral "Outcome"
                    (.cond i
                      (.convert .integral i
                        (.call b callRsEqualityField
                          [
                            .load r,
                            .unary "&" "uint8_t *" fieldVar,
                            .convert .nullPtr "RsSpan *" .null]))
                      (.enumVal "COMPLETE") (.enumVal "INVALID")))),
              .fallback (.ret (.call "Outcome" callScanBase [.load r, .load op]))])]⟩

def walkHeader : Program :=
  let s : Expr := .param "s" "WalkState *"
  let r : Expr := .var "r" "Reader *"
  let header : Expr := .var "header" w8
  let m : Expr := .param "m" "Machine *"
  let op : Expr := .var "op" u
  let dst : Expr := .var "dst" u
  let scan : Expr := .param "scan" b
  let last_ordinal : Expr := .var "last_ordinal" w8
  let length : Expr := .var "length" w8
  let kind : Expr := .var "kind" w8
  let selector : Expr := .var "selector" w8
  let yes_size : Expr := .var "yes_size" w64
  let no_size : Expr := .var "no_size" w64
  let status : Expr := .var "status" "Outcome"
  ⟨"walk_header", "Outcome", "static inline ", [.named "m" "Machine *", .named "scan" b, .named "s" "WalkState *"],
    .block
      [
        .declare
          [.initialized "r" "Reader *" (.unary "&" "Reader *" (.arrow "reader" "Reader" (.load s)))],
        .declare
          [
            .initialized "header" w8
              (.convert .unqual w8
                (.index "const uint8_t"
                  (.load (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" (.load r))))
                  (.post "++" sz (.arrow "pos" sz (.load r)))))],
        .declare
          [
            .initialized "op" u
              (.convert .integral u (.op ">>" i (.convert .integral i (.load header)) (.num 4 i))),
            .initialized "dst" u
              (.convert .integral u (.op "&" i (.convert .integral i (.load header)) (.num 15 i)))],
        .branch
          (.op "&&" i (.unary "!" i (.load (.arrow "deques" "Deques *" (.load m))))
            (.group
              (.op "||" i
                (.op "||" i
                  (.op "||" i
                    (.op "||" i (.op "==" i (.load op) (.convert .integral u (.num 2 i)))
                      (.op "==" i (.load op) (.convert .integral u (.num 8 i))))
                    (.op "==" i (.load op) (.convert .integral u (.num 15 i))))
                  (.group
                    (.op "&&" i
                      (.op "==" i (.load op) (.convert .integral u (.enumVal "OP_REPEAT")))
                      (.load dst))))
                (.op "==" i (.convert .integral i (.load header)) (.hex 0xcf i)))))
          (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent,
        .branch (.unary "!" i (.load scan))
          (.block
            [
              .branch (.unary "!" i (.call b callDebit [.load m, .convert .integral sz (.num 1 i)]))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .eval (.unary "++" w32 (.dot "dispatches" w32 (.arrow "result" "RsResult" (.load m))))])
          .absent,
        .branch
          (.op "&&" i (.load (.arrow "deques" "Deques *" (.load m)))
            (.op "!=" i (.convert .integral i (.load header)) (.hex 0x50 i)))
          (.ret (.call "Outcome" callPackedInstruction [.load m, .load s, .load header, .load scan]))
          .absent,
        .branch (.op "==" i (.load op) (.convert .integral u (.enumVal "OP_REPEAT")))
          (.block
            [
              .declare [.named "last_ordinal" w8, .named "length" w8],
              .branch
                (.op "||" i
                  (.op "||" i
                    (.op "||" i
                      (.op ">=" i (.load (.arrow "loops" u (.load s)))
                        (.convert .integral u (.enumVal "MAX_REPEAT")))
                      (.unary "!" i
                        (.call b callRsByte [.load r, .unary "&" "uint8_t *" last_ordinal])))
                    (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" length])))
                  (.op ">" i (.convert .integral sz (.load length))
                    (.group
                      (.op "-" sz (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r))))
                        (.load (.arrow "pos" sz (.load r)))))))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .branch
                (.op "&&" i (.unary "!" i (.load scan))
                  (.unary "!" i (.call b callChargeRepeat [.load m, .load length])))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .eval
                (.call "void" callEnterRepeat
                  [
                    .load m,
                    .load r,
                    .unary "&" "Frame *"
                      (.index "Frame"
                        (.convert .array "Frame *" (.arrow "frames" "Frame[36]" (.load s)))
                        (.load (.arrow "depth" u (.load s)))),
                    .unary "&" "uint8_t *"
                      (.index w8
                        (.convert .array "uint8_t *" (.arrow "ordinals" "uint8_t[4]" (.load s)))
                        (.load (.arrow "loops" u (.load s)))),
                    .load last_ordinal,
                    .load length,
                    .load scan]),
              .eval (.unary "++" u (.arrow "depth" u (.load s))),
              .eval (.unary "++" u (.arrow "loops" u (.load s)))])
          (.branch (.op "==" i (.load op) (.convert .integral u (.enumVal "OP_POLICY")))
            (.block
              [
                .declare [.named "kind" w8],
                .branch (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" kind]))
                  (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
                .branch
                  (.op "&&" i (.load dst)
                    (.convert .integral i
                      (.call b callRequiresZeroDestination [.convert .integral u (.load kind)])))
                  (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER")))
                  .absent,
                .branch (.op "==" i (.convert .integral i (.load kind)) (.enumVal "P_IF"))
                  (.block
                    [
                      .declare [.named "selector" w8],
                      .declare [.named "yes_size" w64, .named "no_size" w64],
                      .branch
                        (.op "||" i
                          (.op "||" i
                            (.op "||" i
                              (.op ">=" i
                                (.group
                                  (.op "-" u (.load (.arrow "depth" u (.load s)))
                                    (.load (.arrow "loops" u (.load s)))))
                                (.convert .integral u (.enumVal "MAX_IF")))
                              (.unary "!" i
                                (.call b callRsByte [.load r, .unary "&" "uint8_t *" selector])))
                            (.unary "!" i
                              (.call b callRsCompact [.load r, .unary "&" "uint64_t *" yes_size])))
                          (.unary "!" i
                            (.call b callRsCompact [.load r, .unary "&" "uint64_t *" no_size])))
                        (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
                        .absent,
                      .branch
                        (.unary "!" i
                          (.call b callEnterBranch
                            [
                              .load m,
                              .load r,
                              .unary "&" "Frame *"
                                (.index "Frame"
                                  (.convert .array "Frame *" (.arrow "frames" "Frame[36]" (.load s)))
                                  (.load (.arrow "depth" u (.load s)))),
                              .load selector,
                              .load yes_size,
                              .load no_size,
                              .load scan]))
                        (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
                        .absent,
                      .eval (.unary "++" u (.arrow "depth" u (.load s)))])
                  (.branch (.load scan)
                    (.block
                      [
                        .declare
                          [
                            .initialized "status" "Outcome"
                              (.call "Outcome" callScanPolicy
                                [.load r, .convert .integral u (.load kind)])],
                        .branch
                          (.op "!=" i (.convert .integral u (.load status))
                            (.convert .integral u (.enumVal "COMPLETE")))
                          (.ret (.load status)) .absent])
                    (.branch
                      (.unary "!" i
                        (.call b callRsPolicyOp
                          [.load m, .load r, .convert .integral u (.load kind), .load dst]))
                      (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
                      .absent))])
            (.branch (.load scan)
              (.block
                [
                  .branch
                    (.op "!=" i
                      (.convert .integral u (.call "Outcome" callScanBase [.load r, .load op]))
                      (.convert .integral u (.enumVal "COMPLETE")))
                    (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
                    .absent])
              (.branch (.unary "!" i (.call b callRsBaseOp [.load m, .load r, .load op, .load dst]))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent))),
        .ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))]⟩

open RegScript.CSource

def startHandler (init : Driver.StartBody) : Program :=
  let s : Expr := (.param "s" "WalkState *")
  let program : Expr := (.param "program" "RsSpan")
  ⟨"start_walk", "void", "static inline ", [(.named "s" "WalkState *"), (.named "program" "RsSpan")],
    (.block
      [
        (.eval
          (.op "=" "Reader"
            (.arrow "reader" "Reader" (.load s))
            (.load
              (.literal "Reader"
                (.init "Reader" [.load program, .convert .integral sz (.num init.position.toNat i)]))))),
        (.eval
          (.op "=" u
            (.arrow "depth" u (.load s))
            (.op "=" u (.arrow "loops" u (.load s)) (.convert .integral u (.num init.depthAndLoops.toNat i))))),
        (.eval (.op "=" b (.arrow "definition" b (.load s)) (.convert .truth b (if init.definition then .yes else .no))))])⟩

def startWalk : Program := startHandler Driver.startBody

def stepTest (x : Step.Test) : Expr :=
  let s : Expr := (.param "s" "WalkState *")
  let r : Expr := (.var "r" "Reader *")
  let m : Expr := (.param "m" "Machine *")
  let scan : Expr := (.param "scan" b)
  let f : Expr := (.var "f" "Frame *")
  match x with
  | .hasHeader =>
    (.op "!=" i
      (.load (.arrow "pos" sz (.load r)))
      (.load (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))))
  | .empty => (.unary "!" i (.load (.arrow "depth" u (.load s))))
  | .visits => (.load (.arrow "visits_left" w16 (.load f)))
  | .again =>
    (.call b callNextRepeat
      [
        (.load f),
        (.unary "&" "uint8_t *"
          (.index w8
            (.convert .array "uint8_t *" (.arrow "ordinals" "uint8_t[4]" (.load s)))
            (.op "-" u (.load (.arrow "loops" u (.load s))) (.convert .integral u (.num 1 i))))),
        (.load m),
        (.load r)])
  | .execute => (.unary "!" i (.load scan))
  | .falseArm =>
    (.op "&&" i
      (.convert .integral i (.load scan))
      (.op "<" i
        (.load (.arrow "pos" sz (.load r)))
        (.convert .integral sz (.load (.arrow "resume" w32 (.load f))))))

def stepAction (x : Step.Action) : Stmt :=
  let s : Expr := (.param "s" "WalkState *")
  let r : Expr := (.var "r" "Reader *")
  let m : Expr := (.param "m" "Machine *")
  let scan : Expr := (.param "scan" b)
  let outcome : Expr := (.var "outcome" "Outcome")
  let f : Expr := (.var "f" "Frame *")
  match x with
  | .reader =>
    (.declare
      [(.initialized "r" "Reader *" (.unary "&" "Reader *" (.arrow "reader" "Reader" (.load s))))])
  | .header =>
    (.declare
      [
        (.initialized "outcome" "Outcome"
          (.call "Outcome" callWalkHeader
            [(.load m), (.load scan), (.load s)]))])
  | .returnHeader =>
    (.ret
      (.convert .integral "Outcome"
        (.cond u
          (.op "==" i
            (.convert .integral u (.load outcome))
            (.convert .integral u (.enumVal "COMPLETE")))
          (.convert .integral u (.enumVal "WALK_MORE"))
          (.convert .integral u (.load outcome)))))
  | .complete => (.ret (.convert .integral "Outcome" (.enumVal "COMPLETE")))
  | .more => (.ret (.convert .integral "Outcome" (.enumVal "WALK_MORE")))
  | .frame =>
    (.declare
      [
        (.initialized "f" "Frame *"
          (.unary "&" "Frame *"
            (.index "Frame"
              (.convert .array "Frame *" (.arrow "frames" "Frame[36]" (.load s)))
              (.op "-" u (.load (.arrow "depth" u (.load s))) (.convert .integral u (.num 1 i))))))])
  | .decLoops => (.eval (.unary "--" u (.arrow "loops" u (.load s))))
  | .inLoop =>
    (.eval
      (.op "=" b
        (.arrow "in_loop" b (.load m))
        (.convert .truth b
          (.op "!=" i (.load (.arrow "loops" u (.load s))) (.convert .integral u (.num 0 i))))))
  | .outer => (.eval (.op "=" w8 (.arrow "ordinal" w8 (.load m)) (.load (.arrow "outer_ordinal" w8 (.load f)))))
  | .falseLimit =>
    (.eval
      (.op "=" sz
        (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))
        (.convert .integral sz (.load (.arrow "resume" w32 (.load f))))))
  | .pos =>
    (.eval
      (.op "=" sz
        (.arrow "pos" sz (.load r))
        (.convert .integral sz (.load (.arrow "resume" w32 (.load f))))))
  | .limit =>
    (.eval
      (.op "=" sz
        (.dot "len" sz (.arrow "bytes" "RsSpan" (.load r)))
        (.convert .integral sz (.load (.arrow "parent_end" w32 (.load f))))))
  | .decDepth => (.eval (.unary "--" u (.arrow "depth" u (.load s))))

private def stepNote (x : Step.Action) : List Stmt :=
  let r : Expr := (.var "r" "Reader *")
  let m : Expr := (.param "m" "Machine *")
  let scan : Expr := (.param "scan" b)
  match x with
  | .header =>
    [
      (.debug
        (.branch
            (.call b callRsDebugBefore
              [
                (.convert .noop "const Machine *" (.load m)),
                (.load scan),
                (.op "+" "const uint8_t *"
                  (.load (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" (.load r))))
                  (.load (.arrow "pos" sz (.load r))))])
          (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
          .absent))]
  | .complete =>
    [
      (.debug
        (.branch
          (.unary "!" i (.load scan))
          (.eval (.call "void" callRsDebugExit [(.convert .noop "const Machine *" (.load m))]))
          .absent))]
  | .falseLimit => [(.comment "At the true arm's end, scan the adjacent false arm.")]
  | _ => []

def lowerStep : Step.Code → List Stmt
  | .act a => stepNote a ++ [stepAction a]
  | .seq x y => lowerStep x ++ lowerStep y
  | .single c a =>
    [.branch (stepTest c) (stepAction a) .absent]
  | .branch c x => [.branch (stepTest c) (.block (lowerStep x)) .absent]
  | .elseIf c x d y => [.branch (stepTest c) (.block (lowerStep x))
      (.branch (stepTest d) (.block (lowerStep y)) .absent)]

def stepHandler (body : Step.Code) : Program :=
  ⟨"walk_step", "Outcome", "static inline ", [
      .named "m" "Machine *", .named "scan" b,
      .named "s" "WalkState *"],
    .block (lowerStep body)⟩

def walkStep : Program := stepHandler Step.body

private def status : Driver.Status → Expr
  | .invalid => .enumVal "INVALID"
  | .complete => .enumVal "COMPLETE"
  | .marker => .enumVal "SUCCESS_MARKER"
  | .more => .enumVal "WALK_MORE"

def driverHandler (loop : Driver.Loop) : Program :=
  let s : Expr := (.var "s" "WalkState")
  let program : Expr := (.param "program" "RsSpan")
  let outcome : Expr := (.var "outcome" "Outcome")
  let m : Expr := (.param "m" "Machine *")
  let scan : Expr := (.param "scan" b)
  ⟨"walk", "Outcome", "static ", [
      (.named "m" "Machine *"),
      (.named "program" "RsSpan"),
      (.named "scan" b)],
    (.block
      [
        (.declare [(.named "s" "WalkState")]),
        (.eval (.call "void" callStartWalk [(.unary "&" "WalkState *" s), (.load program)])),
        (.declare [(.named "outcome" "Outcome")]),
        (.doLoop
          (.block
            [
              (.eval
                (.op "=" "Outcome" outcome
                  (.call "Outcome" callWalkStep
                    [
                      (.load m),
                      (.load scan),
                      (.unary "&" "WalkState *" s)])))])
          (.op (if loop.repeatOnEqual then "==" else "!=") i
            (.convert .integral u (.load outcome))
            (.convert .integral u (status loop.compareWith)))),
        (.ret (match loop.result with
          | .outcome => .load outcome
          | .constant tag => .convert .integral "Outcome" (status tag)))])⟩

def walk : Program := driverHandler Driver.driver

structure HeaderRules where
  bankMask : Nat
  declaredBit : Nat
  defaultBits : Nat

def headerRules : HeaderRules := ⟨127, 128, 32⟩

def HeaderRules.sentinel (p : HeaderRules) := 2 ^ p.defaultBits - 1

def HeaderRules.contribution (p : HeaderRules) (byte chargeLimit : Nat)
    (read32 : α → Option (Nat × α)) (rest : α) : Option (Nat × α) :=
  if byte &&& p.declaredBit = 0 then some (p.sentinel, rest)
  else (read32 rest).filter (fun v => v.1 ≤ chargeLimit)

def rsDirectoryHeader : Program :=
  let r : Expr := .param "r" "Reader *"
  let first : Expr := .var "first" w8
  let out : Expr := .param "out" "RsDirectoryHeader *"
  let counts : Expr := .var "counts" u
  let routines : Expr := .var "routines" w8
  ⟨"rs_directory_header", b, "static inline ", [.named "r" "Reader *", .named "out" "RsDirectoryHeader *"],
    .block
      [
        .declare [.named "first" w8, .named "routines" w8],
        .branch (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" first]))
          (.ret (.convert .truth b .no)) .absent,
        .eval (.op "=" w32 (.arrow "contribution" w32 (.load out)) (.maxVal headerRules.defaultBits)),
        .branch
          (.op "&&" i (.group (.op "&" i (.convert .integral i (.load first)) (.num headerRules.declaredBit i)))
            (.group
              (.op "||" i
                (.unary "!" i
                  (.call b callRsUleb32
                    [.load r, .unary "&" "uint32_t *" (.arrow "contribution" w32 (.load out))]))
                (.op ">" i (.load (.arrow "contribution" w32 (.load out)))
                  (.convert .integral w32 (.enumVal "RS_BLOCK_COMPUTE_LIMIT"))))))
          (.ret (.convert .truth b .no)) .absent,
        .declare
          [
            .initialized "counts" u
              (.convert .integral u (.op "&" i (.convert .integral i (.load first)) (.num headerRules.bankMask i)))],
        .branch (.op "<" i (.load counts) (.convert .integral u (.num 63 i)))
          (.block
            [
              .eval
                (.op "=" u (.arrow "regions" u (.load out))
                  (.op "&" u (.load counts) (.convert .integral u (.num 7 i)))),
              .eval
                (.op "=" u (.arrow "routines" u (.load out)) (.op ">>" u (.load counts) (.num 3 i))),
              .ret (.convert .truth b .yes)]) .absent,
        .branch (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" routines]))
          (.ret (.convert .truth b .no)) .absent,
        .eval
          (.op "=" u (.arrow "regions" u (.load out))
            (.op "-" u (.load counts) (.convert .integral u (.num 63 i)))),
        .eval (.op "=" u (.arrow "routines" u (.load out)) (.convert .integral u (.load routines))),
        .ret
          (.convert .truth b
            (.op "||" i
              (.op "||" i
                (.op ">=" i (.load (.arrow "regions" u (.load out)))
                  (.convert .integral u (.num 8 i)))
                (.op ">=" i (.convert .integral i (.load routines)) (.num 8 i)))
              (.group
                (.op "&&" i
                  (.op "==" i (.load (.arrow "regions" u (.load out)))
                    (.convert .integral u (.num 7 i)))
                  (.op "==" i (.convert .integral i (.load routines)) (.num 7 i))))))]⟩

def rsReserveTransaction : Program := Reservation.driver.program

/-- Limits common to the entry checks and the pooled execution model.
All amounts here describe bytes except the failed balance, in ticks. -/
structure EntryRules where
  divisor : Nat
  expansion : Nat
  annexTag : UInt8
  pathDepth : Nat
  hashBytes : Nat
  compactThreshold : Nat
  compactBits : Nat
  failedBalance : UInt32

def entryRules : EntryRules where
  divisor := 8
  expansion := 16
  annexTag := 0x50
  pathDepth := 128
  hashBytes := 32
  compactThreshold := 253
  compactBits := 16
  failedBalance := 0

def verifyInput : Program :=
  let result : Expr := (.param "result" "RsResult *")
  let w : Expr := (.param "w" "RsWorkspace *")
  let v : Expr := (.param "v" "const RsVerifier *")
  let items : Expr := (.param "items" "const RsSpan *")
  let count : Expr := (.param "count" sz)
  let vI : Expr := (.var "i" sz)
  let n : Expr := (.var "n" sz)
  let remainingTicks : Expr := (.param "remaining_ticks" "const uint32_t *")
  let physicalProgramBytes : Expr := (.param "physical_program_bytes" sz)
  let physical : Expr := (.var "physical" sz)
  let annex : Expr := (.var "annex" "RsSpan")
  let control : Expr := (.var "control" "RsSpan")
  let declared : Expr := (.var "declared" b)
  let program : Expr := (.var "program" "RsSpan")
  let m : Expr := (.var "m" "Machine")
  let block : Expr := (.var "block" w32)
  let input : Expr := (.var "input" "RsComputeInput")
  let valid : Expr := (.var "valid" b)
  let routines : Expr := (.var "routines" b)
  let status : Expr := (.var "status" "Outcome")
  ⟨"verify_input", b, "static ", [
      (.named "w" "RsWorkspace *"),
      (.named "v" "const RsVerifier *"),
      (.named "items" "const RsSpan *"),
      (.named "count" sz),
      (.named "physical_program_bytes" sz),
      (.named "remaining_ticks" "const uint32_t *"),
      (.named "result" "RsResult *")],
    (.block
      [
        (.branch
          (.load result)
          (.eval
            (.op "=" "RsResult"
              (.unary "*" "RsResult" (.load result))
              (.load
                (.literal "RsResult"
                  (.init "RsResult"
                    [
                      (.convert .integral w32 (.num 0 i)),
                      (.zero w32),
                      (.zero w32),
                      (.zero w32),
                      (.zero w32)])))))
          .absent),
        (.branch
          (.load w)
          (.eval
            (.op "=" "RsWorkspaceError"
              (.arrow "error" "RsWorkspaceError" (.load w))
              (.convert .integral "RsWorkspaceError" (.enumVal "RS_WORKSPACE_OK"))))
          .absent),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op "||" i
                (.op "||" i (.unary "!" i (.load w)) (.unary "!" i (.load v)))
                (.unary "!" i
                  (.convert .unqual "_Bool (*)(void *, RsSpan, RsSpan, RsSpan)"
                    (.arrow "authenticate" "_Bool (*const)(void *, RsSpan, RsSpan, RsSpan)" (.load v)))))
              (.unary "!" i (.load items)))
            (.group
              (.op "&&" i
                (.op "!=" i (.load count) (.convert .integral sz (.num 3 i)))
                (.op "!=" i (.load count) (.convert .integral sz (.num 4 i))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.initialized "physical" sz (.convert .integral sz (.num 1 i)))]),
        (.comment "The item count fits in one CompactSize byte."),
        (.forLoop
          (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
          (.op "<" i (.load vI) (.load count))
          (.unary "++" sz vI)
          (.block
            [
              (.declare
                [
                  (.initialized "n" sz
                    (.convert .unqual sz
                      (.dot "len" "const size_t" (.index "const RsSpan" (.load items) (.load vI)))))]),
              (.branch
                (.op "||" i
                  (.op ">" i (.load n) (.convert .integral sz (.enumVal "RS_MAX_WITNESS")))
                  (.group
                    (.op "&&" i
                      (.load n)
                      (.unary "!" i
                        (.convert .unqual "const uint8_t *"
                          (.dot "data" "const uint8_t *const"
                            (.index "const RsSpan" (.load items) (.load vI))))))))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.op "&&" i
                  (.op "==" i (.load vI) (.convert .integral sz (.num 1 i)))
                  (.load remainingTicks))
                (.eval (.op "=" sz n (.load physicalProgramBytes)))
                .absent),
              (.branch
                (.op ">" i (.load n) (.convert .integral sz (.enumVal "RS_MAX_WITNESS")))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.update "+=" sz sz physical
                  (.op "+" sz
                    (.load n)
                    (.convert .integral sz
                      (.group
                        (.cond u
                          (.op "<" i (.load n) (.convert .integral sz (.num entryRules.compactThreshold i)))
                          (.num 1 u)
                          (.cond u
                            (.op "<=" i (.load n) (.convert .integral sz (.maxVal entryRules.compactBits)))
                            (.num 3 u)
                            (.num 5 u)))))))),
              (.branch
                (.op ">" i (.load physical) (.convert .integral sz (.enumVal "RS_MAX_WITNESS")))
                (.ret (.convert .truth b .no))
                .absent)])),
        (.declare
          [
            (.initialized "program" "RsSpan"
              (.convert .unqual "RsSpan" (.index "const RsSpan" (.load items) (.num 1 i)))),
            (.initialized "control" "RsSpan"
              (.convert .unqual "RsSpan" (.index "const RsSpan" (.load items) (.num 2 i)))),
            (.initialized "annex" "RsSpan"
              (.init "RsSpan" [(.convert .nullPtr "const uint8_t *" (.num 0 i)), (.zero sz)]))]),
        (.branch
          (.op "==" i (.load count) (.convert .integral sz (.num 4 i)))
          (.block
            [
              (.eval
                (.op "=" "RsSpan" annex
                  (.convert .unqual "RsSpan" (.index "const RsSpan" (.load items) (.num 3 i))))),
              (.branch
                (.op "||" i
                  (.unary "!" i (.load (.dot "len" sz annex)))
                  (.op "!=" i
                    (.convert .integral i
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load (.dot "data" "const uint8_t *" annex))
                          (.num 0 i))))
                    (.hex entryRules.annexTag.toNat i)))
                (.ret (.convert .truth b .no))
                .absent)])
          .absent),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op ">" i
                (.load (.dot "len" sz control))
                (.convert .integral sz (.op "+" i (.num 1 i) (.op "*" i (.num entryRules.pathDepth i) (.num entryRules.hashBytes i)))))
              (.op "!=" i
                (.op "%" sz (.load (.dot "len" sz control)) (.convert .integral sz (.num entryRules.hashBytes i)))
                (.convert .integral sz (.num 1 i))))
            (.group
              (.op "&&" i
                (.op "&&" i
                  (.op "!=" i
                    (.convert .integral i
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load (.dot "data" "const uint8_t *" control))
                          (.num 0 i))))
                    (.group (.op "|" i (.enumVal "RS_FLAT_LEAF_VERSION") (.num 1 i))))
                  (.op "!=" i
                    (.convert .integral i
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load (.dot "data" "const uint8_t *" control))
                          (.num 0 i))))
                    (.group (.op "|" i (.enumVal "RS_ROUTINE_LEAF_VERSION") (.num 1 i)))))
                (.op "!=" i
                  (.convert .integral i
                    (.convert .unqual w8
                      (.index "const uint8_t"
                        (.load (.dot "data" "const uint8_t *" control))
                        (.num 0 i))))
                  (.group (.op "|" i (.enumVal "RS_REGISTER_LEAF_VERSION") (.num 1 i)))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "declared" b
              (.convert .truth b
                (.op "==" i
                  (.convert .integral i
                    (.convert .unqual w8
                      (.index "const uint8_t"
                        (.load (.dot "data" "const uint8_t *" control))
                        (.num 0 i))))
                  (.group (.op "|" i (.enumVal "RS_REGISTER_LEAF_VERSION") (.num 1 i))))))]),
        (.branch
          (.op "&&" i
            (.load remainingTicks)
            (.group
              (.op "||" i
                (.op "||" i
                  (.unary "!" i (.load declared))
                  (.op ">" i
                    (.convert .unqual w32 (.unary "*" "const uint32_t" (.load remainingTicks)))
                    (.convert .integral w32
                      (.op "*" i (.enumVal "RS_TICKS_PER_CU") (.enumVal "RS_BLOCK_COMPUTE_LIMIT")))))
                (.op ">" i
                  (.load (.dot "len" sz program))
                  (.op "*" sz (.convert .integral sz (.num entryRules.expansion i)) (.load physical))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.unary "!" i
            (.call b
              (.convert .unqual "_Bool (*)(void *, RsSpan, RsSpan, RsSpan)"
                (.arrow "authenticate" "_Bool (*const)(void *, RsSpan, RsSpan, RsSpan)" (.load v)))
              [
                (.convert .unqual "void *" (.arrow "user" "void *const" (.load v))),
                (.load program),
                (.load control),
                (.load annex)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "m" "Machine"
              (.init "Machine"
                [
                  (.designator ".w" (.load w)),
                  (.designator ".v" (.load v)),
                  (.zero "RsResult"),
                  (.designator ".stream"
                    (.init "Reader"
                      [
                        (.convert .unqual "RsSpan" (.index "const RsSpan" (.load items) (.num 0 i))),
                        (.convert .integral sz (.num 0 i))])),
                  (.zero w16),
                  (.zero w16),
                  (.zero w16),
                  (.designator ".free_head" (.convert .integral w16 (.maxVal 16))),
                  (.zero w8),
                  (.zero b),
                  (.designator ".program_start" (.load (.dot "data" "const uint8_t *" program))),
                  (.designator ".program_length" (.load (.dot "len" sz program))),
                  (.zero w32),
                  (.zero w8),
                  (.zero "uint8_t[7][32]"),
                  (.designator ".curve"
                    (.init "RsCurve"
                      [
                        (.designator ".id" (.num 1 i)),
                        (.designator ".width" (.convert .integral u (.num 66 i))),
                        (.zero "RsSpan")])),
                  (.zero "Deques *")]))]),
        (.declare
          [
            (.initialized "routines" b
              (.convert .truth b
                (.op "==" i
                  (.convert .integral i
                    (.convert .unqual w8
                      (.index "const uint8_t"
                        (.load (.dot "data" "const uint8_t *" control))
                        (.num 0 i))))
                  (.group (.op "|" i (.enumVal "RS_ROUTINE_LEAF_VERSION") (.num 1 i))))))]),
        (.declare [(.named "valid" b)]),
        (.branch
          (.load declared)
          (.block
            [
              (.branch
                (.load remainingTicks)
                (.block
                  [
                    (.eval
                      (.op "=" w32
                        (.dot "remaining" w32 (.dot "result" "RsResult" m))
                        (.convert .unqual w32 (.unary "*" "const uint32_t" (.load remainingTicks)))))])
                (.block
                  [
                    (.declare
                      [
                        (.initialized "block" w32
                          (.convert .integral w32 (.enumVal "RS_BLOCK_COMPUTE_LIMIT")))]),
                    (.declare
                      [
                        (.initialized "input" "RsComputeInput"
                          (.init "RsComputeInput"
                            [
                              (.load physical),
                              (.convert .noop "const RsSpan *" (.unary "&" "RsSpan *" program))]))]),
                    (.branch
                      (.unary "!" i
                        (.call b callRsReserveTransaction
                          [
                            (.unary "&" "uint32_t *" block),
                            (.convert .noop "const RsComputeInput *"
                              (.unary "&" "RsComputeInput *" input)),
                            (.convert .integral sz (.num 1 i)),
                            (.unary "&" "uint32_t *"
                              (.dot "remaining" w32 (.dot "result" "RsResult" m)))]))
                      (.ret (.convert .truth b .no))
                      .absent)])),
              (.eval
                (.op "=" b valid
                  (.convert .truth b
                    (.op "&&" i
                      (.convert .integral i
                        (.call b callDebit
                          [
                            (.unary "&" "Machine *" m),
                            (.call sz callUnits
                              [(.load (.dot "len" sz program)), (.convert .integral sz (.num entryRules.divisor i))])]))
                      (.convert .integral i
                        (.call b callRunDequeProgram [(.unary "&" "Machine *" m), (.load program)]))))))])
          (.block
            [
              (.eval
                (.op "=" w32
                  (.dot "remaining" w32 (.dot "result" "RsResult" m))
                  (.op "+" u
                    (.num 656 u)
                    (.op "*" u (.num 4 u) (.cast .integral w32 (.load physical)))))),
              (.declare
                [
                  (.initialized "status" "Outcome"
                    (.convert .integral "Outcome"
                      (.cond u
                        (.convert .integral i (.load routines))
                        (.convert .integral u (.enumVal "COMPLETE"))
                        (.convert .integral u
                          (.call "Outcome" callWalk
                            [
                              (.unary "&" "Machine *" m),
                              (.load program),
                              (.convert .truth b .yes)])))))]),
              (.eval
                (.op "=" b valid
                  (.convert .truth b
                    (.op "==" i
                      (.convert .integral u (.load status))
                      (.convert .integral u (.enumVal "SUCCESS_MARKER")))))),
              (.branch
                (.op "==" i
                  (.convert .integral u (.load status))
                  (.convert .integral u (.enumVal "COMPLETE")))
                (.block
                  [
                    (.eval
                      (.call "void *" callMemset
                        [
                          (.convert .bit "void *"
                            (.convert .array "uint16_t *"
                              (.arrow "length" "uint16_t[1015]" (.load w)))),
                          (.num 0 i),
                          (.op "*" "unsigned long"
                            (.convert .integral "unsigned long" (.enumVal "RS_REGISTERS"))
                            (.sizeOfExpr
                              (.group
                                (.index w16
                                  (.convert .array "uint16_t *"
                                    (.arrow "length" "uint16_t[1015]" (.load w)))
                                  (.num 0 i)))))])),
                    (.eval
                      (.op "=" b valid
                        (.convert .truth b
                          (.op "&&" i
                            (.op "&&" i
                              (.op "&&" i
                                (.group
                                  (.cond i
                                    (.convert .integral i (.load routines))
                                    (.convert .integral i
                                      (.call b callRunRoutines
                                        [
                                          (.unary "&" "Machine *" m),
                                          (.load program),
                                          (.load physical)]))
                                    (.op "==" i
                                      (.convert .integral u
                                        (.call "Outcome" callWalk
                                          [
                                            (.unary "&" "Machine *" m),
                                            (.load program),
                                            (.convert .truth b .no)]))
                                      (.convert .integral u (.enumVal "COMPLETE")))))
                                (.unary "!" i (.load (.dot "main_count" w16 m))))
                              (.unary "!" i (.load (.dot "alt_count" w16 m))))
                            (.op "==" i
                              (.load (.dot "pos" sz (.dot "stream" "Reader" m)))
                              (.load
                                (.dot "len" sz (.dot "bytes" "RsSpan" (.dot "stream" "Reader" m)))))))))])
                .absent)])),
        (.branch
          (.op "||" i
            (.unary "!" i (.call b callRsWorkspaceFinish [(.load w)]))
            (.unary "!" i (.load valid)))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.load result)
          (.eval
            (.op "=" "RsResult"
              (.unary "*" "RsResult" (.load result))
              (.load (.dot "result" "RsResult" m))))
          .absent),
        (.ret (.convert .truth b .yes))])⟩

def rsVerify : Program :=
  let w : Expr := (.param "w" "RsWorkspace *")
  let v : Expr := (.param "v" "const RsVerifier *")
  let items : Expr := (.param "items" "const RsSpan *")
  let count : Expr := (.param "count" sz)
  let result : Expr := (.param "result" "RsResult *")
  ⟨"rs_verify", b, "", [
      (.named "w" "RsWorkspace *"),
      (.named "v" "const RsVerifier *"),
      (.named "items" "const RsSpan *"),
      (.named "count" sz),
      (.named "result" "RsResult *")],
    (.block
      [
        (.ret
          (.call b callVerifyInput
            [
              (.load w),
              (.load v),
              (.load items),
              (.load count),
              (.convert .integral sz (.num 0 i)),
              (.convert .nullPtr "const uint32_t *" .null),
              (.load result)]))])⟩

def rsVerifyPooled : Program :=
  let result : Expr := (.param "result" "RsResult *")
  let remainingTicks : Expr := (.param "remaining_ticks" "uint32_t *")
  let w : Expr := (.param "w" "RsWorkspace *")
  let v : Expr := (.param "v" "const RsVerifier *")
  let items : Expr := (.param "items" "const RsSpan *")
  let count : Expr := (.param "count" sz)
  let physicalProgramBytes : Expr := (.param "physical_program_bytes" sz)
  let receipt : Expr := (.var "receipt" "RsResult")
  let ok : Expr := (.var "ok" b)
  ⟨"rs_verify_pooled", b, "", [
      (.named "w" "RsWorkspace *"),
      (.named "v" "const RsVerifier *"),
      (.named "items" "const RsSpan *"),
      (.named "count" sz),
      (.named "physical_program_bytes" sz),
      (.named "remaining_ticks" "uint32_t *"),
      (.named "result" "RsResult *")],
    (.block
      [
        (.declare [(.named "receipt" "RsResult")]),
        (.branch
          (.load result)
          (.eval
            (.op "=" "RsResult"
              (.unary "*" "RsResult" (.load result))
              (.load
                (.literal "RsResult"
                  (.init "RsResult"
                    [
                      (.convert .integral w32 (.num 0 i)),
                      (.zero w32),
                      (.zero w32),
                      (.zero w32),
                      (.zero w32)])))))
          .absent),
        (.branch
          (.unary "!" i (.load remainingTicks))
          (.block
            [
              (.branch
                (.load w)
                (.eval
                  (.op "=" "RsWorkspaceError"
                    (.arrow "error" "RsWorkspaceError" (.load w))
                    (.convert .integral "RsWorkspaceError" (.enumVal "RS_WORKSPACE_OK"))))
                .absent),
              (.ret (.convert .truth b .no))])
          .absent),
        (.declare
          [
            (.initialized "ok" b
              (.call b callVerifyInput
                [
                  (.load w),
                  (.load v),
                  (.load items),
                  (.load count),
                  (.load physicalProgramBytes),
                  (.convert .noop "const uint32_t *" (.load remainingTicks)),
                  (.unary "&" "RsResult *" receipt)]))]),
        (.eval
          (.op "=" w32
            (.unary "*" w32 (.load remainingTicks))
            (.cond w32
              (.convert .integral i (.load ok))
              (.load (.dot "remaining" w32 receipt))
              (.convert .integral w32 (.num entryRules.failedBalance.toNat i))))),
        (.branch
          (.op "&&" i (.convert .integral i (.load ok)) (.load result))
          (.eval (.op "=" "RsResult" (.unary "*" "RsResult" (.load result)) (.load receipt)))
          .absent),
        (.ret (.load ok))])⟩

def programs := [
  skipVector,
  scanBase,
  requiresZeroDestination,
  packedPolicy,
  scanPolicy,
  enterRepeat,
  enterBranch,
  nextRepeat,
  scanDequeOp,
  walkHeader,
  startWalk,
  walkStep,
  walk,
  rsDirectoryHeader,
  rsReserveTransaction,
  verifyInput,
  rsVerify,
  rsVerifyPooled,
  packedConstant,
  packedControl,
  packedInstruction]

def sourcePrograms := programs.filter (·.name != rsDirectoryHeader.name)

end RegScript.RestrictedC.Verifier.Walk
