import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Batch

private def callBatchArgument : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan, unsigned int, _Bool)"
    (.fn "batch_argument" "_Bool (Machine *, Reader *, RsSpan, unsigned int, _Bool)"))
private def callBatchVisit : Expr :=
  (.convert .function "_Bool (*)(Machine *, const WalkState *, RsSpan, RsSpan, RsSpan, _Bool)"
    (.fn "batch_visit" "_Bool (Machine *, const WalkState *, RsSpan, RsSpan, RsSpan, _Bool)"))
private def callCallDequeRoutine : Expr :=
  (.convert .function "_Bool (*)(Machine *, const DequeRoutine *, unsigned int, unsigned int)"
    (.fn "call_deque_routine" "_Bool (Machine *, const DequeRoutine *, unsigned int, unsigned int)"))
private def callCalloc : Expr :=
  (.convert .function "void *(*)(unsigned long, unsigned long)"
    (.fn "calloc" "void *(unsigned long, unsigned long)"))
private def callDebit : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
private def callRsDirectoryHeader : Expr :=
  .convert .function "_Bool (*)(Reader *, RsDirectoryHeader *)"
    (.fn "rs_directory_header" "_Bool (Reader *, RsDirectoryHeader *)")

private def callRsDirectoryRanges : Expr :=
  .convert .function "_Bool (*)(Reader *, DequeRoutine *, unsigned int)"
    (.fn "rs_directory_ranges" "_Bool (Reader *, DequeRoutine *, unsigned int)")

private def callDequeLayout : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int *)"
    (.fn "deque_layout" "_Bool (Machine *, Reader *, unsigned int *)"))
private def callFree : Expr :=
  (.convert .function "void (*)(void *)" (.fn "free" "void (void *)"))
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
private def callRsDebugBefore : Expr :=
  (.convert .function "_Bool (*)(const Machine *, _Bool, const uint8_t *)"
    (.fn "rs_debug_before" "_Bool (const Machine *, _Bool, const uint8_t *)"))
private def callRsDequePeek : Expr :=
  (.convert .function "_Bool (*)(const Deques *, unsigned int, uint64_t, RsSpan *)"
    (.fn "rs_deque_peek" "_Bool (const Deques *, unsigned int, uint64_t, RsSpan *)"))
private def callRsTake : Expr :=
  (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
    (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
private def callRsUleb32 : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint32_t *)"
    (.fn "rs_uleb32" "_Bool (Reader *, uint32_t *)"))
private def callRsWriteValue : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
    (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
private def callScanDequeRoutine : Expr :=
  (.convert .function "Outcome (*)(Machine *, DequeRoutine *)"
    (.fn "scan_deque_routine" "Outcome (Machine *, DequeRoutine *)"))
private def callStartWalk : Expr :=
  (.convert .function "void (*)(WalkState *, RsSpan)" (.fn "start_walk" "void (WalkState *, RsSpan)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))
private def callWalk : Expr :=
  (.convert .function "Outcome (*)(Machine *, RsSpan, _Bool)"
    (.fn "walk" "Outcome (Machine *, RsSpan, _Bool)"))
private def callWalkStep : Expr :=
  (.convert .function "Outcome (*)(Machine *, _Bool, WalkState *)"
    (.fn "walk_step" "Outcome (Machine *, _Bool, WalkState *)"))

def callDequeRoutine : Program :=
  let vDef : Expr := (.param "def" "const DequeRoutine *")
  let loops : Expr := (.param "loops" u)
  let depth : Expr := (.param "depth" u)
  let s : Expr := (.var "s" "WalkState")
  let m : Expr := (.param "m" "Machine *")
  ⟨"call_deque_routine", b, "static ", [
      (.named "m" "Machine *"),
      (.named "def" "const DequeRoutine *"),
      (.named "depth" u),
      (.named "loops" u)],
    (.block
      [
        (.branch
          (.op "||" i
            (.op ">" i
              (.op "+" u
                (.convert .unqual u (.arrow "repeats" "const unsigned int" (.load vDef)))
                (.load loops))
              (.convert .integral u (.enumVal "MAX_REPEAT")))
            (.op ">" i
              (.op "+" u
                (.convert .unqual u (.arrow "conditionals" "const unsigned int" (.load vDef)))
                (.group (.op "-" u (.load depth) (.load loops))))
              (.convert .integral u (.enumVal "MAX_IF"))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.named "s" "WalkState")]),
        (.eval
          (.call "void" callStartWalk
            [
              (.unary "&" "WalkState *" s),
              (.convert .unqual "RsSpan" (.arrow "body" "const RsSpan" (.load vDef)))])),
        (.eval (.op "=" b (.dot "definition" b s) (.convert .truth b .yes))),
        (.eval (.op "=" u (.dot "depth" u s) (.load depth))),
        (.eval (.op "=" u (.dot "loops" u s) (.load loops))),
        (.whileLoop
          (.op "||" i
            (.op ">" i (.load (.dot "depth" u s)) (.load depth))
            (.op "<" i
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
                        (.convert .truth b .no),
                        (.unary "&" "WalkState *" s)]))
                  (.convert .integral u (.enumVal "WALK_MORE")))
                (.ret (.convert .truth b .no))
                .absent)])),
        (.ret (.convert .truth b .yes))])⟩

/-- Every non-scan record performs these effects before the first argument.
The debit can fail, so instruction order is part of the program. -/
inductive DispatchStep where
  | debit (ticks : Nat)
  | increment

def DispatchStep.stmt (m : Expr) : DispatchStep → Stmt
  | .debit ticks =>
    .branch (.unary "!" i (.call b callDebit [.load m, .convert .integral sz (.num ticks i)]))
      (.ret (.convert .truth b .no)) .absent
  | .increment => .eval (.unary "++" w32 (.dot "dispatches" w32 (.arrow "result" "RsResult" (.load m))))

structure BatchRules where
  cursorLimitBits : Nat
  cursorBits : Nat
  firstCursor : Nat
  shift : Nat
  signMask : Nat
  negativeBias : Nat
  argumentBase : Nat
  argumentUnit : Nat
  dispatch : List DispatchStep
  firstRegister : Nat
  tableUnit : Nat
  firstOrdinal : Nat
  throughLast : Bool
  resetUnit : Nat
  clearByte : Nat

def batchRules : BatchRules where
  cursorLimitBits := 8
  cursorBits := 32
  firstCursor := 1
  shift := 1
  signMask := 1
  negativeBias := 1
  argumentBase := 1
  argumentUnit := 8
  dispatch := [.debit 1, .increment]
  firstRegister := 0
  tableUnit := 8
  firstOrdinal := 0
  throughLast := true
  resetUnit := 8
  clearByte := 0

def BatchRules.maxCursors (p : BatchRules) := 2 ^ p.cursorLimitBits - 1
def BatchRules.cursorType (p : BatchRules) := s!"uint{p.cursorBits}_t"
def BatchRules.cursorBytes (p : BatchRules) := p.cursorBits / 8
def BatchRules.resetWord (p : BatchRules) := p.clearByte * 0x01010101
def BatchRules.visits (p : BatchRules) (last : Nat) :=
  (if p.throughLast then last + 1 else last) - p.firstOrdinal

def BatchRules.delta (p : BatchRules) (n : Nat) : Int :=
  let half : Int := ↑(n >>> p.shift)
  if n &&& p.signMask = 0 then half else -half - p.negativeBias

def BatchRules.argument (p : BatchRules) : Program :=
  let r : Expr := (.param "r" "Reader *")
  let source : Expr := (.var "source" w8)
  let banks : Expr := (.param "banks" "RsSpan")
  let n : Expr := (.var "n" w32)
  let value : Expr := (.var "value" "RsSpan")
  let scan : Expr := (.param "scan" b)
  let m : Expr := (.param "m" "Machine *")
  let slot : Expr := (.var "slot" u)
  let previous : Expr := (.var "previous" p.cursorType)
  let cursor : Expr := (.var "cursor" "uint8_t *")
  let delta : Expr := (.var "delta" "int64_t")
  let age : Expr := (.var "age" "int64_t")
  let reg : Expr := (.param "reg" u)
  ⟨"batch_argument", b, "static ", [
      (.named "m" "Machine *"),
      (.named "r" "Reader *"),
      (.named "banks" "RsSpan"),
      (.named "reg" u),
      (.named "scan" b)],
    (.block
      [
        (.declare [(.named "source" w8)]),
        (.declare [(.named "n" w32)]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" source)]))
              (.op ">" i (.convert .integral sz (.load source)) (.load (.dot "len" sz banks))))
            (.unary "!" i (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" n)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.named "value" "RsSpan")]),
        (.branch
          (.op "==" i (.convert .integral i (.load source)) (.num 0 i))
          (.block
            [
              (.branch
                (.op "||" i
                  (.op ">" i (.load n) (.convert .integral w32 (.enumVal "RS_VALUE_BYTES")))
                  (.unary "!" i
                    (.call b callRsTake
                      [(.load r), (.convert .integral sz (.load n)), (.unary "&" "RsSpan *" value)])))
                (.ret (.convert .truth b .no))
                .absent)])
          (.branch
            (.unary "!" i (.load scan))
            (.block
              [
                (.declare
                  [
                    (.initialized "slot" u
                      (.convert .integral u
                        (.op "-" i (.convert .integral i (.load source)) (.num p.firstCursor i))))]),
                (.declare
                  [
                    (.initialized "cursor" "uint8_t *"
                      (.op "+" "uint8_t *"
                        (.load
                          (.arrow "ages" "uint8_t *" (.load (.arrow "deques" "Deques *" (.load m)))))
                        (.op "*" "unsigned long"
                          (.sizeOfTy p.cursorType)
                          (.convert .integral "unsigned long" (.load slot)))))]),
                (.declare [(.named "previous" p.cursorType)]),
                (.eval
                  (.call "void *" callMemcpy
                    [
                      (.convert .bit "void *" (.unary "&" (p.cursorType ++ " *") previous)),
                      (.convert .bit "const void *" (.load cursor)),
                      (.sizeOfExpr (.group previous))])),
                (.declare
                  [
                    (.initialized "delta" "int64_t"
                      (.convert .integral "int64_t" (.op ">>" w32 (.load n) (.num p.shift i))))]),
                (.branch
                  (.op "&" w32 (.load n) (.convert .integral w32 (.num p.signMask i)))
                  (.eval
                    (.op "=" "int64_t" delta
                      (.op "-" "int64_t"
                        (.unary "-" "int64_t" (.load delta))
                        (.convert .integral "int64_t" (.num p.negativeBias i)))))
                  .absent),
                (.declare
                  [
                    (.initialized "age" "int64_t"
                      (.op "+" "int64_t"
                        (.convert .integral "int64_t" (.load previous))
                        (.load delta)))]),
                (.branch
                  (.op "||" i
                    (.op "<" i (.load age) (.convert .integral "int64_t" (.num 0 i)))
                    (.unary "!" i
                      (.call b callRsDequePeek
                        [
                          (.convert .noop "const Deques *"
                            (.load (.arrow "deques" "Deques *" (.load m)))),
                          (.convert .integral u
                            (.convert .unqual w8
                              (.index "const uint8_t"
                                (.load (.dot "data" "const uint8_t *" banks))
                                (.load slot)))),
                          (.cast .integral w64 (.load age)),
                          (.unary "&" "RsSpan *" value)])))
                  (.ret (.convert .truth b .no))
                  .absent),
                (.comment "A live slot is always within the 520,000-byte arena."),
                (.eval (.op "=" p.cursorType previous (.cast .integral p.cursorType (.load age)))),
                (.eval
                  (.call "void *" callMemcpy
                    [
                      (.convert .bit "void *" (.load cursor)),
                      (.convert .bit "const void *" (.unary "&" (p.cursorType ++ " *") previous)),
                      (.sizeOfExpr (.group previous))]))])
            .absent)),
        (.ret
          (.convert .truth b
            (.op "||" i
              (.convert .integral i (.load scan))
              (.group
                (.op "&&" i
                  (.convert .integral i
                    (.call b callDebit
                      [
                        (.load m),
                        (.op "+" sz
                          (.convert .integral sz (.num p.argumentBase i))
                          (.call sz callUnits
                            [(.load (.dot "len" sz value)), (.convert .integral sz (.num p.argumentUnit i))]))]))
                  (.convert .integral i
                    (.call b callRsWriteValue [(.load m), (.load reg), (.load value)])))))))])⟩

def BatchRules.visit (p : BatchRules) : Program :=
  let payload : Expr := (.param "payload" "RsSpan")
  let r : Expr := (.var "r" "Reader")
  let scan : Expr := (.param "scan" b)
  let m : Expr := (.param "m" "Machine *")
  let id : Expr := (.var "id" w8)
  let arities : Expr := (.param "arities" "RsSpan")
  let vI : Expr := (.var "i" u)
  let banks : Expr := (.param "banks" "RsSpan")
  let s : Expr := (.param "s" "const WalkState *")
  ⟨"batch_visit", b, "static ", [
      (.named "m" "Machine *"),
      (.named "s" "const WalkState *"),
      (.named "arities" "RsSpan"),
      (.named "banks" "RsSpan"),
      (.named "payload" "RsSpan"),
      (.named "scan" b)],
    (.block
      [
        (.declare
          [
            (.initialized "r" "Reader"
              (.init "Reader" [(.load payload), (.convert .integral sz (.num 0 i))]))]),
        (.whileLoop
          (.op "<" i (.load (.dot "pos" sz r)) (.load (.dot "len" sz payload)))
          (.block
            [
              (.declare [(.named "id" w8)]),
              (.debug
                (.branch
                  (.op "&&" i
                    (.unary "!" i (.load scan))
                    (.convert .integral i
                      (.call b callRsDebugBefore
                        [
                          (.convert .noop "const Machine *" (.load m)),
                          (.convert .truth b .no),
                          (.op "+" "const uint8_t *"
                            (.load (.dot "data" "const uint8_t *" payload))
                            (.load (.dot "pos" sz r)))])))
                  (.ret (.convert .truth b .no))
                  .absent)),
              (.branch
                (.op "||" i
                  (.unary "!" i
                    (.call b callRsByte [(.unary "&" "Reader *" r), (.unary "&" "uint8_t *" id)]))
                  (.op ">=" i (.convert .integral sz (.load id)) (.load (.dot "len" sz arities))))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.unary "!" i (.load scan))
                (.block (p.dispatch.map (DispatchStep.stmt m)))
                .absent),
              (.forLoop
                (.declare [(.initialized "i" u (.convert .integral u (.num p.firstRegister i)))])
                (.op "<" i
                  (.load vI)
                  (.convert .integral u
                    (.convert .unqual w8
                      (.index "const uint8_t"
                        (.load (.dot "data" "const uint8_t *" arities))
                        (.load id)))))
                (.unary "++" u vI)
                (.branch
                  (.unary "!" i
                    (.call b callBatchArgument
                      [(.load m), (.unary "&" "Reader *" r), (.load banks), (.load vI), (.load scan)]))
                  (.ret (.convert .truth b .no))
                  .absent)),
              (.branch
                (.op "&&" i
                  (.unary "!" i (.load scan))
                  (.unary "!" i
                    (.call b callCallDequeRoutine
                      [
                        (.load m),
                        (.unary "&" "const DequeRoutine *"
                          (.index "const DequeRoutine"
                            (.load
                              (.arrow "routines" "const DequeRoutine *"
                                (.load (.arrow "deques" "Deques *" (.load m)))))
                            (.load id))),
                        (.op "+" u
                          (.convert .unqual u (.arrow "depth" "const unsigned int" (.load s)))
                          (.convert .integral u (.num 1 i))),
                        (.op "+" u
                          (.convert .unqual u (.arrow "loops" "const unsigned int" (.load s)))
                          (.convert .integral u (.num 1 i)))])))
                (.ret (.convert .truth b .no))
                .absent)])),
        (.ret (.convert .truth b .yes))])⟩

def BatchRules.frame (p : BatchRules) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let s : Expr := (.param "s" "WalkState *")
  let r : Expr := (.var "r" "Reader *")
  let last : Expr := (.var "last" w8)
  let length : Expr := (.var "length" w32)
  let d : Expr := (.var "d" "Deques *")
  let arities : Expr := (.var "arities" "RsSpan")
  let cursors : Expr := (.var "cursors" w8)
  let banks : Expr := (.var "banks" "RsSpan")
  let payload : Expr := (.var "payload" "RsSpan")
  let scan : Expr := (.param "scan" b)
  let vI : Expr := (.var "i" sz)
  let vI2 : Expr := (.var "i" u)
  let cursorBytes : Expr := (.var "cursor_bytes" sz)
  let inLoop : Expr := (.var "in_loop" b)
  let ordinal : Expr := (.var "ordinal" w8)
  ⟨"deque_batch", b, "static ", [(.named "m" "Machine *"), (.named "s" "WalkState *"), (.named "scan" b)],
    (.block
      [
        (.declare [(.initialized "d" "Deques *" (.load (.arrow "deques" "Deques *" (.load m))))]),
        (.declare
          [(.initialized "r" "Reader *" (.unary "&" "Reader *" (.arrow "reader" "Reader" (.load s))))]),
        (.declare [(.named "length" w32)]),
        (.declare [(.named "last" w8), (.named "cursors" w8)]),
        (.declare
          [(.named "arities" "RsSpan"), (.named "banks" "RsSpan"), (.named "payload" "RsSpan")]),
        (.branch
          (.op "||" i
            (.op "||" i
              (.op "||" i
                (.op "||" i
                  (.op "||" i
                    (.op "||" i
                      (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" last)]))
                      (.unary "!" i
                        (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" length)])))
                    (.unary "!" i (.load length)))
                  (.unary "!" i
                    (.call b callRsTake
                      [
                        (.load r),
                        (.convert .integral sz (.load (.arrow "routine_count" u (.load d)))),
                        (.unary "&" "RsSpan *" arities)])))
                (.unary "!" i (.call b callRsByte [(.load r), (.unary "&" "uint8_t *" cursors)])))
              (.unary "!" i
                (.call b callRsTake
                  [(.load r), (.convert .integral sz (.load cursors)), (.unary "&" "RsSpan *" banks)])))
            (.unary "!" i
              (.call b callRsTake
                [(.load r), (.convert .integral sz (.load length)), (.unary "&" "RsSpan *" payload)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.load scan)
          (.block
            [
              (.branch
                (.op ">" i
                  (.convert .integral "unsigned long" (.load cursors))
                  (.op "/" "unsigned long"
                    (.convert .integral "unsigned long"
                      (.group
                        (.op "-" u
                          (.convert .integral u (.enumVal "RS_DEQUE_BYTES"))
                          (.load (.arrow "bank_bytes" u (.load d))))))
                    (.sizeOfTy p.cursorType)))
                (.ret (.convert .truth b .no))
                .absent),
              (.forLoop
                (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
                (.op "<" i (.load vI) (.load (.dot "len" sz arities)))
                (.unary "++" sz vI)
                (.branch
                  (.op ">" i
                    (.convert .integral i
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load (.dot "data" "const uint8_t *" arities))
                          (.load vI))))
                    (.enumVal "RS_REGISTERS"))
                  (.ret (.convert .truth b .no))
                  .absent)),
              (.forLoop
                (.declare [(.initialized "i" sz (.convert .integral sz (.num 0 i)))])
                (.op "<" i (.load vI) (.load (.dot "len" sz banks)))
                (.unary "++" sz vI)
                (.branch
                  (.op ">=" i
                    (.convert .integral u
                      (.convert .unqual w8
                        (.index "const uint8_t"
                          (.load (.dot "data" "const uint8_t *" banks))
                          (.load vI))))
                    (.load (.arrow "count" u (.load d))))
                  (.ret (.convert .truth b .no))
                  .absent)),
              (.branch
                (.op ">" i (.convert .integral u (.load cursors)) (.load (.arrow "max_cursors" u (.load d))))
                (.eval (.op "=" u (.arrow "max_cursors" u (.load d)) (.convert .integral u (.load cursors))))
                .absent),
              (.ret
                (.call b callBatchVisit
                  [
                    (.load m),
                    (.convert .noop "const WalkState *" (.load s)),
                    (.load arities),
                    (.load banks),
                    (.load payload),
                    (.convert .truth b .yes)]))])
          .absent),
        (.branch
          (.unary "!" i
            (.call b callDebit
              [
                (.load m),
                (.call sz callUnits
                  [
                    (.op "+" sz (.load (.dot "len" sz arities)) (.load (.dot "len" sz banks))),
                    (.convert .integral sz (.num p.tableUnit i))])]))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.initialized "in_loop" b (.load (.arrow "in_loop" b (.load m))))]),
        (.declare [(.initialized "ordinal" w8 (.load (.arrow "ordinal" w8 (.load m))))]),
        (.declare
          [
            (.initialized "cursor_bytes" sz
              (.op "*" "unsigned long"
                (.sizeOfTy p.cursorType)
                (.convert .integral "unsigned long" (.load cursors))))]),
        (.eval (.op "=" b (.arrow "in_loop" b (.load m)) (.convert .truth b .yes))),
        (.forLoop
          (.declare [(.initialized "i" u (.convert .integral u (.num p.firstOrdinal i)))])
          (.op (if p.throughLast then "<=" else "<") i (.load vI2) (.convert .integral u (.load last)))
          (.unary "++" u vI2)
          (.block
            [
              (.eval (.op "=" w8 (.arrow "ordinal" w8 (.load m)) (.cast .integral w8 (.load vI2)))),
              (.branch
                (.unary "!" i
                  (.call b callDebit
                    [
                      (.load m),
                      (.call sz callUnits [(.load cursorBytes), (.convert .integral sz (.num p.resetUnit i))])]))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.load cursors)
                (.eval
                  (.call "void *" callMemset
                    [
                      (.convert .bit "void *" (.load (.arrow "ages" "uint8_t *" (.load d)))),
                      (.num p.clearByte i),
                      (.load cursorBytes)]))
                .absent),
              (.branch
                (.unary "!" i
                  (.call b callBatchVisit
                    [
                      (.load m),
                      (.convert .noop "const WalkState *" (.load s)),
                      (.load arities),
                      (.load banks),
                      (.load payload),
                      (.convert .truth b .no)]))
                (.ret (.convert .truth b .no))
                .absent)])),
        (.eval (.op "=" b (.arrow "in_loop" b (.load m)) (.load inLoop))),
        (.eval (.op "=" w8 (.arrow "ordinal" w8 (.load m)) (.load ordinal))),
        (.ret (.convert .truth b .yes))])⟩

def scanDequeRoutine : Program :=
  let s : Expr := (.var "s" "WalkState")
  let vDef : Expr := (.param "def" "DequeRoutine *")
  let m : Expr := (.param "m" "Machine *")
  let conditionals : Expr := (.var "conditionals" u)
  let status := Expr.var "status" "Outcome"
  ⟨"scan_deque_routine", "Outcome", "static ", [(.named "m" "Machine *"), (.named "def" "DequeRoutine *")],
    (.block
      [
        (.declare [(.named "s" "WalkState")]),
        (.eval
          (.call "void" callStartWalk
            [(.unary "&" "WalkState *" s), (.load (.arrow "body" "RsSpan" (.load vDef)))])),
        (.eval (.op "=" b (.dot "definition" b s) (.convert .truth b .yes))),
        (.eval
          (.op "=" u
            (.arrow "conditionals" u (.load vDef))
            (.op "=" u (.arrow "repeats" u (.load vDef)) (.convert .integral u (.num 0 i))))),
        (.whileLoop
          (.op "||" i
            (.load (.dot "depth" u s))
            (.op "<" i
              (.load (.dot "pos" sz (.dot "reader" "Reader" s)))
              (.load (.dot "len" sz (.dot "bytes" "RsSpan" (.dot "reader" "Reader" s))))))
          (.block
            [
              .declare [.initialized "status" "Outcome"
                (.call "Outcome" callWalkStep
                  [.load m, .convert .truth b .yes, .unary "&" "WalkState *" s])],
              .branch (.op "!=" i (.convert .integral u (.load status))
                (.convert .integral u (.enumVal "WALK_MORE")))
                (.ret (.load status)) .absent,
              (.branch
                (.op ">" i (.load (.dot "loops" u s)) (.load (.arrow "repeats" u (.load vDef))))
                (.eval (.op "=" u (.arrow "repeats" u (.load vDef)) (.load (.dot "loops" u s))))
                .absent),
              (.declare
                [
                  (.initialized "conditionals" u
                    (.op "-" u (.load (.dot "depth" u s)) (.load (.dot "loops" u s))))]),
              (.branch
                (.op ">" i (.load conditionals) (.load (.arrow "conditionals" u (.load vDef))))
                (.eval (.op "=" u (.arrow "conditionals" u (.load vDef)) (.load conditionals)))
                .absent)])),
        (.ret (.convert .integral "Outcome" (.enumVal "COMPLETE")))])⟩

/-- A newly declared array starts full. Unlike its variable-width
prefix, its occupancy is a property of the bank, not the element. -/
inductive InitialCount where
  | capacity
  | empty

def InitialCount.value (cap : Nat) : InitialCount → Nat
  | .capacity => cap
  | .empty => 0

private def InitialCount.expr (cap : Expr) : InitialCount → Expr
  | .capacity => .load cap
  | .empty => .convert .integral w32 (.num 0 i)

structure DirectoryRules where
  banks : Nat
  routines : Nat
  initialBytes : Nat
  widthRanges : Nat
  lengthBytes : Nat
  arrayCount : InitialCount
  dequeCount : InitialCount
  first : Nat
  lookback : Nat

def directory : DirectoryRules where
  banks := 64
  routines := 255
  initialBytes := 0
  widthRanges := 2
  lengthBytes := 2
  arrayCount := .capacity
  dequeCount := .empty
  first := 0
  lookback := 1

def DirectoryRules.bankType (p : DirectoryRules) := s!"DequeBank[{p.banks}]"
def DirectoryRules.routineType (p : DirectoryRules) := s!"DequeRoutine[{p.routines}]"

def DirectoryRules.layout (directory : DirectoryRules) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let count : Expr := (.var "count" u)
  let header : Expr := .var "header" "RsDirectoryHeader"
  let d : Expr := (.var "d" "Deques *")
  let size : Expr := (.param "size" "unsigned int *")
  let vI : Expr := (.var "i" w32)
  let code : Expr := (.var "code" w32)
  let cap : Expr := (.var "cap" w32)
  let array : Expr := (.var "array" b)
  let vVariable : Expr := (.var "variable" b)
  let width : Expr := (.var "width" u)
  let stride : Expr := (.var "stride" u)
  ⟨"deque_layout", b, "static ", [(.named "m" "Machine *"), (.named "r" "Reader *"), (.named "size" "unsigned int *")],
    (.block
      [
        (.declare [(.initialized "d" "Deques *" (.load (.arrow "deques" "Deques *" (.load m))))]),
        .declare [.named "header" "RsDirectoryHeader"],
        .branch
          (.op "||" i
            (.unary "!" i
              (.call b callRsDirectoryHeader [.load r, .unary "&" "RsDirectoryHeader *" header]))
            (.unary "!" i
              (.call b callDebit
                [
                  .load m,
                  .convert .integral sz
                    (.op "+" u (.load (.dot "regions" u header)) (.load (.dot "routines" u header)))])))
          (.ret (.convert .truth b .no)) .absent,
        .eval (.op "=" u (.arrow "routine_count" u (.load d)) (.load (.dot "routines" u header))),
        .declare [.initialized "count" u (.load (.dot "regions" u header))],
        .branch (.unary "!" i (.load count))
          (.block
            [
              .eval (.op "=" u (.arrow "count" u (.load d)) (.convert .integral u (.num 1 i))),
              .eval
                (.op "=" "uint16_t *" (.arrow "default_lengths" "uint16_t *" (.load d))
                  (.op "+" "uint16_t *"
                    (.convert .array "uint16_t *"
                      (.arrow "length" "uint16_t[1015]"
                        (.load (.arrow "w" "RsWorkspace *" (.load m)))))
                    (.enumVal "RS_REGISTERS"))),
              .eval
                (.op "=" "DequeBank"
                  (.index "DequeBank"
                    (.convert .array "DequeBank *" (.arrow "banks" directory.bankType (.load d)))
                    (.num 0 i))
                  (.load
                    (.literal "DequeBank"
                      (.init "DequeBank"
                        [
                          .zero w32,
                          .designator ".capacity" (.convert .integral w32 (.enumVal "RS_STACK_LIMIT")),
                          .zero w32,
                          .zero w32,
                          .designator ".width" (.convert .integral u (.enumVal "RS_VALUE_BYTES")),
                          .designator ".stride" (.convert .integral u (.enumVal "RS_VALUE_BYTES"))])))),
              .eval
                (.op "=" u (.unary "*" u (.load size))
                  (.convert .integral u (.enumVal "RS_DEQUE_BYTES"))),
              .ret (.convert .truth b .yes)]) .absent,
        (.eval (.op "=" u (.arrow "count" u (.load d)) (.load count))),
        (.eval (.op "=" u (.unary "*" u (.load size)) (.convert .integral u (.num directory.initialBytes i)))),
        (.forLoop
          (.declare [(.initialized "i" w32 (.convert .integral w32 (.num 0 i)))])
          (.op "<" i (.load vI) (.load count))
          (.unary "++" w32 vI)
          (.block
            [
              (.declare [(.named "code" w32), (.named "cap" w32)]),
              (.branch
                (.op "||" i
                  (.op "||" i
                    (.unary "!" i (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" code)]))
                    (.unary "!" i (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" cap)])))
                  (.unary "!" i (.load cap)))
                (.ret (.convert .truth b .no))
                .absent),
              (.declare
                [
                  (.initialized "array" b
                    (.convert .truth b
                      (.op ">=" i (.load code) (.convert .integral w32 (.enumVal "RS_ARRAY_FLAG")))))]),
              (.branch
                (.load array)
                (.eval
                  (.update "-=" w32 w32 code (.convert .integral w32 (.enumVal "RS_ARRAY_FLAG"))))
                .absent),
              (.branch
                (.op "||" i
                  (.unary "!" i (.load code))
                  (.op ">" i
                    (.load code)
                    (.convert .integral w32 (.op "*" i (.num directory.widthRanges i) (.enumVal "RS_VALUE_BYTES")))))
                (.ret (.convert .truth b .no))
                .absent),
              (.declare
                [
                  (.initialized "variable" b
                    (.convert .truth b
                      (.op ">" i (.load code) (.convert .integral w32 (.enumVal "RS_VALUE_BYTES")))))]),
              (.declare
                [
                  (.initialized "width" u
                    (.cond w32
                      (.convert .integral i (.load vVariable))
                      (.op "-" w32 (.load code) (.convert .integral w32 (.enumVal "RS_VALUE_BYTES")))
                      (.load code)))]),
              (.declare
                [
                  (.initialized "stride" u
                    (.cond u
                      (.convert .integral i (.load vVariable))
                      (.op "+" u (.load width) (.convert .integral u (.num directory.lengthBytes i)))
                      (.load width)))]),
              (.branch
                (.op ">" i
                  (.load cap)
                  (.op "/" u
                    (.group
                      (.op "-" u
                        (.convert .integral u (.enumVal "RS_DEQUE_BYTES"))
                        (.load (.unary "*" u (.load size)))))
                    (.load stride)))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.op "=" "DequeBank"
                  (.index "DequeBank"
                    (.convert .array "DequeBank *" (.arrow "banks" directory.bankType (.load d)))
                    (.load vI))
                  (.load
                    (.literal "DequeBank"
                      (.init "DequeBank"
                        [
                          (.designator ".offset" (.load (.unary "*" u (.load size)))),
                          (.designator ".capacity" (.load cap)),
                          (.zero w32),
                          (.designator ".count"
                            (.cond w32
                              (.convert .integral i (.load array))
                              (directory.arrayCount.expr cap)
                              (directory.dequeCount.expr cap))),
                          (.designator ".width" (.load width)),
                          (.designator ".stride" (.load stride))]))))),
              (.branch
                (.load array)
                (.eval (.op "=" b (.arrow "has_arrays" b (.load d)) (.convert .truth b .yes)))
                .absent),
              (.eval
                (.update "+=" u u (.unary "*" u (.load size)) (.op "*" u (.load cap) (.load stride))))])),
        (.ret (.convert .truth b .yes))])⟩

def DirectoryRules.ranges (directory : DirectoryRules) : Program :=
  let idx : Expr := .var "i" u
  let count : Expr := .param "count" u
  let r : Expr := .param "r" "Reader *"
  let size : Expr := .var "size" w32
  let defs : Expr := .param "defs" "DequeRoutine *"
  ⟨"rs_directory_ranges", b, "static inline ", [.named "r" "Reader *", .named "defs" "DequeRoutine *", .named "count" u],
    .block
      [
        .forLoop (.declare [.initialized "i" u (.convert .integral u (.num directory.first i))])
          (.op "<" i (.load idx) (.load count)) (.unary "++" u idx)
          (.block
            [
              .declare [.named "size" w32],
              .branch
                (.op "||" i
                  (.unary "!" i (.call b callRsUleb32 [.load r, .unary "&" "uint32_t *" size]))
                  (.group (.op "&&" i (.unary "!" i (.load idx)) (.unary "!" i (.load size)))))
                (.ret (.convert .truth b .no)) .absent,
              .eval
                (.op "=" sz
                  (.dot "len" sz
                    (.dot "body" "RsSpan" (.index "DequeRoutine" (.load defs) (.load idx))))
                  (.convert .integral sz (.load size)))]),
        .forLoop (.declare [.initialized "i" u (.convert .integral u (.num directory.first i))])
          (.op "<" i (.load idx) (.load count)) (.unary "++" u idx)
          (.block
            [
              .branch
                (.unary "!" i
                  (.load
                    (.dot "len" sz
                      (.dot "body" "RsSpan" (.index "DequeRoutine" (.load defs) (.load idx))))))
                (.eval
                  (.op "=" "RsSpan"
                    (.dot "body" "RsSpan" (.index "DequeRoutine" (.load defs) (.load idx)))
                    (.load
                      (.dot "body" "RsSpan"
                        (.index "DequeRoutine" (.load defs)
                          (.op "-" u (.load idx) (.convert .integral u (.num directory.lookback i))))))))
                (.branch
                  (.unary "!" i
                    (.call b callRsTake
                      [
                        .load r,
                        .load
                          (.dot "len" sz
                            (.dot "body" "RsSpan" (.index "DequeRoutine" (.load defs) (.load idx)))),
                        .unary "&" "RsSpan *"
                          (.dot "body" "RsSpan" (.index "DequeRoutine" (.load defs) (.load idx)))]))
                  (.ret (.convert .truth b .no)) .absent)]),
        .ret (.convert .truth b .yes)]⟩

def runDequeProgram : Program :=
  let program : Expr := (.param "program" "RsSpan")
  let m : Expr := (.param "m" "Machine *")
  let d : Expr := (.var "d" "Deques")
  let reader : Expr := (.var "reader" "Reader")
  let idx := Expr.var "i" u
  let routine := Expr.var "routine" "Outcome"
  let defs : Expr := (.var "defs" directory.routineType)
  let main : Expr := (.var "main" "RsSpan")
  let status : Expr := (.var "status" "Outcome")
  let cursorBytes : Expr := (.var "cursor_bytes" sz)
  let w : Expr := (.var "w" "RsWorkspace *")
  let size : Expr := (.var "size" sz)
  let reserve : Expr := (.var "reserve" sz)
  let owned : Expr := (.var "owned" "uint8_t *")
  let storage : Expr := (.var "storage" "uint8_t *")
  let ok : Expr := (.var "ok" b)
  ⟨"run_deque_program", b, "static ", [(.named "m" "Machine *"), (.named "program" "RsSpan")],
    (.block
      [
        (.declare
          [
            (.initialized "reader" "Reader"
              (.init "Reader" [(.load program), (.convert .integral sz (.num 0 i))]))]),
        (.declare
          [
            (.initialized "d" "Deques"
              (.init "Deques"
                [
                  (.init directory.bankType
                    [
                      (.filling
                        [
                          (.zero "DequeBank"),
                          (.init "DequeBank"
                            [
                              (.convert .integral w32 (.num 0 i)),
                              (.zero w32),
                              (.zero w32),
                              (.zero w32),
                              (.zero u),
                              (.zero u)])])]),
                  (.zero b),
                  (.zero u),
                  (.zero u),
                  (.zero u),
                  (.zero u),
                  (.zero "uint16_t *"),
                  (.zero "uint8_t *"),
                  (.zero "const DequeRoutine *"),
                  (.zero "uint8_t *")]))]),
        (.declare [(.mk "defs" directory.routineType none (some "MAX_ROUTINES") false)]),
        (.eval (.op "=" "Deques *" (.arrow "deques" "Deques *" (.load m)) (.unary "&" "Deques *" d))),
        (.declare [(.named "main" "RsSpan")]),
        .branch
          (.op "||" i
            (.op "||" i
              (.unary "!" i
                (.call b callDequeLayout
                  [
                    .load m,
                    .unary "&" "Reader *" reader,
                    .unary "&" "unsigned int *" (.dot "bank_bytes" u d)]))
              (.unary "!" i
                (.call b callRsDirectoryRanges
                  [
                    .unary "&" "Reader *" reader,
                    .convert .array "DequeRoutine *" defs,
                    .load (.dot "routine_count" u d)])))
            (.unary "!" i
              (.call b callRsTake
                [
                  .unary "&" "Reader *" reader,
                  .op "-" sz (.load (.dot "len" sz program)) (.load (.dot "pos" sz reader)),
                  .unary "&" "RsSpan *" main]))) (.ret (.convert .truth b .no)) .absent,
        .eval
          (.op "=" "const DequeRoutine *" (.dot "routines" "const DequeRoutine *" d)
            (.convert .noop "const DequeRoutine *" (.convert .array "DequeRoutine *" defs))),
        .forLoop (.declare [.initialized "i" u (.convert .integral u (.num 0 i))])
          (.op "<" i (.load idx) (.load (.dot "routine_count" u d))) (.unary "++" u idx)
          (.block
            [
              .branch
                (.op "&&" i (.load idx)
                  (.op "==" i
                    (.load
                      (.dot "data" "const uint8_t *"
                        (.dot "body" "RsSpan"
                          (.index "DequeRoutine" (.convert .array "DequeRoutine *" defs) (.load idx)))))
                    (.load
                      (.dot "data" "const uint8_t *"
                        (.dot "body" "RsSpan"
                          (.index "DequeRoutine" (.convert .array "DequeRoutine *" defs)
                            (.op "-" u (.load idx) (.convert .integral u (.num 1 i)))))))))
                (.block
                  [
                    .eval
                      (.op "=" "DequeRoutine"
                        (.index "DequeRoutine" (.convert .array "DequeRoutine *" defs) (.load idx))
                        (.load
                          (.index "DequeRoutine" (.convert .array "DequeRoutine *" defs)
                            (.op "-" u (.load idx) (.convert .integral u (.num 1 i)))))),
                    .next]) .absent,
              .declare
                [
                  .initialized "routine" "Outcome"
                    (.call "Outcome" callScanDequeRoutine
                      [
                        .load m,
                        .unary "&" "DequeRoutine *"
                          (.index "DequeRoutine" (.convert .array "DequeRoutine *" defs) (.load idx))])],
              .branch
                (.op "!=" i (.convert .integral u (.load routine))
                  (.convert .integral u (.enumVal "COMPLETE")))
                (.ret
                  (.convert .truth b
                    (.op "==" i (.convert .integral u (.load routine))
                      (.convert .integral u (.enumVal "SUCCESS_MARKER"))))) .absent]),
        (.declare
          [
            (.initialized "status" "Outcome"
              (.call "Outcome" callWalk
                [
                  (.load m),
                  (.load main),
                  (.convert .truth b .yes)]))]),
        (.branch
          (.op "!=" i
            (.convert .integral u (.load status))
            (.convert .integral u (.enumVal "COMPLETE")))
          (.ret
            (.convert .truth b
              (.op "==" i
                (.convert .integral u (.load status))
                (.convert .integral u (.enumVal "SUCCESS_MARKER")))))
          .absent),
        (.eval
          (.call "void *" callMemset
            [
              (.convert .bit "void *"
                (.convert .array "uint16_t *"
                  (.arrow "length" "uint16_t[1015]" (.load (.arrow "w" "RsWorkspace *" (.load m)))))),
              (.num 0 i),
              (.op "*" "unsigned long"
                (.convert .integral "unsigned long" (.enumVal "RS_REGISTERS"))
                (.sizeOfExpr
                  (.group
                    (.index w16
                      (.convert .array "uint16_t *"
                        (.arrow "length" "uint16_t[1015]"
                          (.load (.arrow "w" "RsWorkspace *" (.load m)))))
                      (.num 0 i)))))])),
        (.comment "Banks replace the stacks for this entire leaf. Reuse the resident stack cells after the named registers whenever the arena fits."),
        (.declare
          [
            (.initialized "cursor_bytes" sz
              (.op "*" "unsigned long"
                (.sizeOfTy w32)
                (.convert .integral "unsigned long" (.load (.dot "max_cursors" u d)))))]),
        (.declare
          [
            (.initialized "size" sz
              (.op "+" sz (.load cursorBytes) (.convert .integral sz (.load (.dot "bank_bytes" u d)))))]),
        (.declare [(.initialized "w" "RsWorkspace *" (.load (.arrow "w" "RsWorkspace *" (.load m))))]),
        (.declare
          [
            (.initialized "reserve" sz
              (.op "*" sz
                (.cast .integral sz
                  (.group
                    (.op "-" u
                      (.load (.arrow "resident_slots" u (.load w)))
                      (.convert .integral u (.enumVal "RS_REGISTERS")))))
                (.convert .integral sz (.load (.arrow "cell_width" u (.load w))))))]),
        (.declare [(.initialized "owned" "uint8_t *" (.convert .nullPtr "uint8_t *" .null))]),
        (.declare
          [
            (.initialized "storage" "uint8_t *"
              (.op "+" "uint8_t *"
                (.convert .array "uint8_t *" (.arrow "payload" "uint8_t[]" (.load w)))
                (.op "*" u
                  (.convert .integral u (.enumVal "RS_REGISTERS"))
                  (.load (.arrow "cell_width" u (.load w))))))]),
        (.branch
          (.op "||" i
            (.convert .integral i (.load (.dot "has_arrays" b d)))
            (.op ">" i (.load size) (.load reserve)))
          (.block
            [
              (.comment "Fresh zero backing makes every initially live slot a valid value."),
              (.eval
                (.op "=" "uint8_t *" owned
                  (.convert .bit "uint8_t *"
                    (.cond "void *"
                      (.convert .integral i (.load (.dot "has_arrays" b d)))
                      (.call "void *" callCalloc
                        [(.convert .integral "unsigned long" (.num 1 i)), (.load size)])
                      (.call "void *" callMalloc [(.load size)]))))),
              (.branch
                (.unary "!" i (.load owned))
                (.block
                  [
                    (.eval
                      (.op "=" "RsWorkspaceError"
                        (.arrow "error" "RsWorkspaceError" (.load w))
                        (.convert .integral "RsWorkspaceError" (.enumVal "RS_WORKSPACE_ALLOCATION")))),
                    (.ret (.convert .truth b .no))])
                .absent),
              (.eval (.op "=" "uint8_t *" storage (.load owned)))])
          .absent),
        (.eval (.op "=" "uint8_t *" (.dot "ages" "uint8_t *" d) (.load storage))),
        (.eval
          (.op "=" "uint8_t *"
            (.dot "arena" "uint8_t *" d)
            (.op "+" "uint8_t *" (.load storage) (.load cursorBytes)))),
        (.declare
          [
            (.initialized "ok" b
              (.convert .truth b
                (.op "&&" i
                  (.op "==" i
                    (.convert .integral u
                      (.call "Outcome" callWalk
                        [
                          (.load m),
                          (.load main),
                          (.convert .truth b .no)]))
                    (.convert .integral u (.enumVal "COMPLETE")))
                  (.op "==" i
                    (.load (.dot "pos" sz (.arrow "stream" "Reader" (.load m))))
                    (.load
                      (.dot "len" sz (.dot "bytes" "RsSpan" (.arrow "stream" "Reader" (.load m)))))))))]),
        (.eval (.call "void" callFree [(.convert .bit "void *" (.load owned))])),
        (.ret (.load ok))])⟩

def programs := [
  callDequeRoutine,
  batchRules.argument,
  batchRules.visit,
  batchRules.frame,
  scanDequeRoutine,
  directory.layout,
  directory.ranges,
  runDequeProgram]

def sourcePrograms := programs.filter (·.name != directory.ranges.name)

end RegScript.RestrictedC.Verifier.Batch
