import RegScript.Verifier.Programs.Reader
import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Batch

private def callBatchArgument : Expr :=
  (.convert .function "_Bool (*)(Machine *, Reader *, unsigned int, _Bool)"
    (.fn "batch_argument" "_Bool (Machine *, Reader *, unsigned int, _Bool)"))
private def callBatchVisit : Expr :=
  .convert .function "Outcome (*)(Machine *, WalkState *, unsigned int, _Bool, _Bool)"
    (.fn "rs_batch_visit" "Outcome (Machine *, WalkState *, unsigned int, _Bool, _Bool)")

private def callCallDequeRoutine : Expr :=
  .convert .function "_Bool (*)(Machine *, WalkState *, const DequeRoutine *, _Bool)"
    (.fn "call_deque_routine" "_Bool (Machine *, WalkState *, const DequeRoutine *, _Bool)")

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
private def callMemset : Expr :=
  (.convert .function "void *(*)(void *, int, unsigned long)"
    (.fn "memset" "void *(void *, int, unsigned long)"))
private def callRsByte : Expr :=
  (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
private def callRsCursor : Expr :=
  (.convert .function "_Bool (*)(Deques *, uint32_t, uint32_t, unsigned int *, uint64_t *)"
    (.fn "rs_cursor" "_Bool (Deques *, uint32_t, uint32_t, unsigned int *, uint64_t *)"))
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
private def callRunDequeMain : Expr :=
  .convert .function "_Bool (*)(Machine *, RsSpan)" (.fn "run_deque_main" "_Bool (Machine *, RsSpan)")
private def callWalk : Expr :=
  (.convert .function "Outcome (*)(Machine *, RsSpan, _Bool)"
    (.fn "walk" "Outcome (Machine *, RsSpan, _Bool)"))
private def callWalkStep : Expr :=
  (.convert .function "Outcome (*)(Machine *, _Bool, WalkState *)"
    (.fn "rs_walk_step" "Outcome (Machine *, _Bool, WalkState *)"))

def callDequeRoutine : Program :=
  let m : Expr := .param "m" "Machine *"
  let d : Expr := .var "d" "Deques *"
  let vDef : Expr := .param "def" "const DequeRoutine *"
  let s : Expr := .param "s" "WalkState *"
  let saved : Expr := .var "saved" "ReturnFrame *"
  let batch : Expr := .param "batch" b
  ⟨"call_deque_routine", b, "static ", [
      .named "m" "Machine *",
      .named "s" "WalkState *",
      .named "def" "const DequeRoutine *",
      .named "batch" b],
    .block
      [
        .declare [.initialized "d" "Deques *" (.load (.arrow "deques" "Deques *" (.load m)))],
        .branch
          (.op "||" i
            (.op "||" i
              (.op ">=" i (.load (.arrow "call_count" u (.load d)))
                (.load (.arrow "routine_count" u (.load d))))
              (.op ">" i
                (.op "+" u (.convert .unqual u (.arrow "repeats" "const unsigned int" (.load vDef)))
                  (.load (.arrow "loops" u (.load s))))
                (.convert .integral u (.enumVal "MAX_REPEAT"))))
            (.op ">" i
              (.op "+" u
                (.convert .unqual u (.arrow "conditionals" "const unsigned int" (.load vDef)))
                (.group
                  (.op "-" u (.load (.arrow "depth" u (.load s)))
                    (.load (.arrow "loops" u (.load s))))))
              (.convert .integral u (.enumVal "MAX_IF")))) (.ret (.convert .truth b .no))
          .absent,
        .declare
          [
            .initialized "saved" "ReturnFrame *"
              (.unary "&" "ReturnFrame *"
                (.index "ReturnFrame" (.load (.arrow "frames" "ReturnFrame *" (.load d)))
                  (.post "++" u (.arrow "call_count" u (.load d)))))],
        .eval
          (.op "=" w32 (.arrow "start" w32 (.load saved))
            (ProgramReader.position (.load m)
              (.unary "&" "Reader *" (.arrow "reader" "Reader" (.load s))) (.convert .integral sz (.num 0)))),
        .eval
          (.op "=" w32 (.arrow "length" w32 (.load saved))
            (.cast .integral w32
              (.load (.dot "len" sz (.dot "bytes" "RsSpan" (.arrow "reader" "Reader" (.load s))))))),
        .eval
          (.op "=" w32 (.arrow "resume" w32 (.load saved))
            (.cast .integral w32 (.load (.dot "pos" sz (.arrow "reader" "Reader" (.load s)))))),
        .eval
          (.op "=" w8 (.arrow "depth" w8 (.load saved))
            (.cast .integral w8 (.load (.arrow "depth" u (.load s))))),
        .eval (.op "=" b (.arrow "batch" b (.load saved)) (.load batch)),
        .eval
          (.op "=" "Reader" (.arrow "reader" "Reader" (.load s))
            (.load
              (.literal "Reader"
                (.init "Reader"
                  [
                    .convert .unqual "RsSpan" (.arrow "body" "const RsSpan" (.load vDef)),
                    .convert .integral sz (.num 0 i)])))),
        .ret (.convert .truth b .yes)]⟩

/-- Every non-scan record performs these effects before the first argument.
The debit can fail, so instruction order is part of the program. -/
inductive DispatchStep where
  | debit (ticks : Nat)
  | increment

def DispatchStep.stmt (m : Expr) : DispatchStep → Stmt
  | .debit ticks =>
    .branch (.unary "!" i (.call b callDebit [.load m, .convert .integral sz (.num ticks i)]))
      (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent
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
  clearByte := 0

def BatchRules.maxCursors (p : BatchRules) := 2 ^ p.cursorLimitBits - 1
def BatchRules.cursorType (p : BatchRules) := s!"uint{p.cursorBits}_t"
def BatchRules.bindingType (p : BatchRules) := s!"uint8_t[{p.maxCursors}]"
def BatchRules.cursorBytes (p : BatchRules) := p.cursorBits / 8
def BatchRules.resetWord (p : BatchRules) := p.clearByte * 0x01010101
def BatchRules.delta (p : BatchRules) (n : Nat) : Int :=
  let half : Int := ↑(n >>> p.shift)
  if n &&& p.signMask = 0 then half else -half - p.negativeBias

def BatchRules.argument (p : BatchRules) : Program :=
  let r : Expr := (.param "r" "Reader *")
  let source : Expr := (.var "source" w32)
  let n : Expr := (.var "n" w32)
  let value : Expr := (.var "value" "RsSpan")
  let m : Expr := (.param "m" "Machine *")
  let bank : Expr := (.var "bank" u)
  let scan : Expr := (.param "scan" b)
  let age : Expr := (.var "age" w64)
  let reg : Expr := (.param "reg" u)
  ⟨"batch_argument", b, "static ", [
      (.named "m" "Machine *"), (.named "r" "Reader *"), (.named "reg" u), (.named "scan" b)],
    (.block
      [
        (.declare [(.named "source" w32), (.named "n" w32)]),
        (.branch
          (.op "||" i
            (.unary "!" i (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" source)]))
            (.unary "!" i (.call b callRsUleb32 [(.load r), (.unary "&" "uint32_t *" n)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.named "value" "RsSpan")]),
        (.branch
          (.op "==" i (.load source) (.convert .integral w32 (.num 0 i)))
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
          (.block
            [
              (.declare [(.named "bank" u)]),
              (.declare [(.named "age" w64)]),
              (.branch
                (.unary "!" i
                  (.call b callRsCursor
                    [
                      (.load (.arrow "deques" "Deques *" (.load m))),
                      (.load source),
                      (.load n),
                      (.unary "&" "unsigned int *" bank),
                      (.cond "uint64_t *"
                        (.convert .integral i (.load scan))
                        (.convert .nullPtr "uint64_t *" .null)
                        (.unary "&" "uint64_t *" age))]))
                (.ret (.convert .truth b .no))
                .absent),
              (.branch
                (.op "&&" i
                  (.unary "!" i (.load scan))
                  (.unary "!" i
                    (.call b callRsDequePeek
                      [
                        (.convert .noop "const Deques *"
                          (.load (.arrow "deques" "Deques *" (.load m)))),
                        (.load bank),
                        (.load age),
                        (.unary "&" "RsSpan *" value)])))
                (.ret (.convert .truth b .no))
                .absent)])),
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
  let m : Expr := .param "m" "Machine *"
  let s : Expr := .param "s" "WalkState *"
  let header : Expr := .param "header" u
  let restore : Expr := .var "restore" b
  let d : Expr := .var "d" "Deques *"
  let r : Expr := .var "r" "Reader *"
  let id : Expr := .var "id" w8
  let more : Expr := .param "more" b
  let scan : Expr := .param "scan" b
  let batch : Expr := .var "batch" b
  let vDef : Expr := .var "def" "const DequeRoutine *"
  let idx : Expr := .var "i" u
  ⟨"rs_batch_visit", "Outcome", "", [
      .named "m" "Machine *",
      .named "s" "WalkState *",
      .named "header" u,
      .named "scan" b,
      .named "more" b],
    .block
      [
        .declare [.initialized "d" "Deques *" (.load (.arrow "deques" "Deques *" (.load m)))],
        .declare
          [.initialized "r" "Reader *" (.unary "&" "Reader *" (.arrow "reader" "Reader" (.load s)))],
        .declare
          [
            .initialized "batch" b
              (.convert .truth b (.op "==" i (.load header) (.convert .integral u (.hex 0x5d i))))],
        .declare
          [
            .initialized "restore" b
              (.convert .truth b (.op "==" i (.load header) (.convert .integral u (.hex 0x5e i))))],
        .branch
          (.op "&&" i (.convert .integral i (.load restore))
            (.group
              (.op "||" i (.convert .integral i (.load (.arrow "definition" b (.load s))))
                (.load (.arrow "call_count" u (.load d))))))
          (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
        .doLoop
          (.block
            [
              .declare [.named "id" w8],
              .branch (.unary "!" i (.call b callRsByte [.load r, .unary "&" "uint8_t *" id]))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .branch
                (.op "&&" i (.convert .integral i (.load more))
                  (.op "==" i (.convert .integral i (.load id)) (.num 255 i)))
                (.ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))) .absent,
              .branch
                (.op ">=" i (.convert .integral u (.load id))
                  (.load (.arrow "routine_count" u (.load d))))
                (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent,
              .declare
                [
                  .initialized "def" "const DequeRoutine *"
                    (.unary "&" "const DequeRoutine *"
                      (.index "const DequeRoutine"
                        (.load (.arrow "routines" "const DequeRoutine *" (.load d)))
                        (.load id)))],
              .branch (.op "&&" i (.unary "!" i (.load scan)) (.convert .integral i (.load batch)))
                (.block
                  (.debug (.branch
                      (.call b callRsDebugBefore
                        [
                          .convert .noop "const Machine *" (.load m),
                          .convert .truth b .no,
                          ProgramReader.readerAt (.load r)
                            (.op "-" sz (.load (.arrow "pos" sz (.load r))) (.convert .integral sz (.num 1)))])
                      (.ret (.convert .integral "Outcome" (.enumVal "INVALID")))
                      .absent) :: p.dispatch.map (DispatchStep.stmt m)))
                .absent,
              .branch
                (.op "&&" i (.unary "!" i (.load scan)) (.convert .integral i (.load restore)))
                (.eval
                  (.op "=" w16 (.arrow "preserve" w16 (.load d))
                    (.convert .integral w16
                      (.op "^" i (.hex 0x7fff i)
                        (.convert .integral i
                          (.convert .unqual w16 (.arrow "return_mask" "const uint16_t" (.load vDef))))))))
                .absent,
              .forLoop (.declare [.initialized "i" u (.convert .integral u (.num p.firstRegister i))])
                (.op "<" i (.load idx)
                  (.convert .integral u
                    (.convert .unqual w8 (.arrow "arity" "const uint8_t" (.load vDef)))))
                (.unary "++" u idx)
                (.branch
                  (.unary "!" i
                    (.call b callBatchArgument [.load m, .load r, .load idx, .load scan]))
                  (.ret (.convert .integral "Outcome" (.enumVal "INVALID"))) .absent),
              .branch
                (.op "&&" i (.convert .integral i (.load (.arrow "definition" b (.load s))))
                  (.op ">=" i
                    (.convert .unqual "const uint8_t *"
                      (.dot "data" "const uint8_t *const"
                        (.arrow "body" "const RsSpan" (.load vDef))))
                    (ProgramReader.readerAt (.load r) (.convert .integral sz (.num 0)))))
                (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER")))
                .absent,
              .branch (.unary "!" i (.load scan))
                (.ret
                  (.convert .integral "Outcome"
                    (.cond i
                      (.convert .integral i
                        (.call b callCallDequeRoutine [.load m, .load s, .load vDef, .load batch]))
                      (.enumVal "COMPLETE") (.enumVal "INVALID")))) .absent,
              .eval (.op "=" b more (.convert .truth b .yes))]) (.load batch),
        .ret (.convert .integral "Outcome" (.enumVal "COMPLETE"))]⟩

/-- The ordinary scanner positions a scratch reader after one instruction,
before a branch body. A BATCH record uses the direct call shape so that
the next record stays unread until the callee returns. -/
def pageRead : Program :=
  let m := Expr.load (.param "m" "Machine *")
  let r := Expr.load (.param "r" "Reader *")
  let more := Expr.load (.param "more" b)
  let probe := Expr.var "probe" "WalkState"
  let scratch := Expr.unary "&" "WalkState *" probe
  let pos := Expr.dot "pos" sz (.dot "reader" "Reader" probe)
  let advance := Stmt.eval (.unary "++" sz pos)
  let peek := fun (tag : Nat) =>
    Expr.op "==" i (.convert .integral i (ProgramReader.peek r)) (.hex tag i)
  let fail := Stmt.ret (.convert .truth b .no)
  let failed := fun (success : String) (outcome : Expr) =>
    Expr.op "!=" i (.convert .integral u outcome) (.convert .integral u (.enumVal success))
  let check := Expr.convert .function "_Bool (*)(Machine *, Reader *, size_t, _Bool)"
    (.fn "rs_page_instruction" "_Bool (Machine *, Reader *, size_t, _Bool)")
  ⟨"rs_page_read", b, "", [.named "m" "Machine *", .named "r" "Reader *", .named "more" b],
    .block [
      .branch (.op "==" i (.load (.arrow "pos" sz r))
        (.load (.dot "len" sz (.arrow "bytes" "RsSpan" r))))
        (.ret (.convert .truth b .yes)) .absent,
      .comment "On a nonempty range a successful scan step consumes one header and returns WALK_MORE.",
      .declare [.named "probe" "WalkState"],
      .eval (.call "void" callStartWalk [scratch, .load (.arrow "bytes" "RsSpan" r)]),
      .eval (.op "=" sz pos (.load (.arrow "pos" sz r))),
      .branch (.op "||" i (.convert .integral i more) (peek 0x5d))
        (.block [
          .branch (.unary "!" i more) advance .absent,
          .branch (.op "&&" i (.convert .integral i more) (peek 0xff)) advance
            (.branch (failed "COMPLETE" (.call "Outcome" callBatchVisit
              [m, scratch, .convert .integral u (.hex 0x5c i), .convert .truth b .yes,
                .convert .truth b .no])) fail .absent)])
        (.branch (failed "WALK_MORE" (.call "Outcome" callWalkStep
          [m, .convert .truth b .yes, scratch])) fail .absent),
      .ret (.call b check [m,r,.load pos,more])]⟩

private def pageGuard (m s : Expr) (more : Bool) : Stmt :=
  let pages := Expr.load (.var "pages" "RsPageReads *")
  let visit := Expr.call b (.convert .function "_Bool (*)(Machine *, Reader *, _Bool)"
    (.fn "rs_page_read" "_Bool (Machine *, Reader *, _Bool)")) [
      .load m, .unary "&" "Reader *" (.dot "reader" "Reader" s),
      .convert .truth b (if more then .yes else .no)]
  .branch (.op "&&" i pages (.unary "!" i visit)) (.ret (.convert .truth b .no)) .absent

def BatchRules.frame (_p : BatchRules) : Program :=
  let m : Expr := .param "m" "Machine *"
  let d : Expr := .var "d" "Deques *"
  let returns : Expr := .var "frames" "ReturnFrame[255]"
  let shadow : Expr := .var "shadow" "RegisterShadow"
  let s : Expr := .var "s" "WalkState"
  let main : Expr := .param "main" "RsSpan"
  let saved : Expr := .var "saved" "const ReturnFrame *"
  let status : Expr := .var "status" "Outcome"
  ⟨"run_deque_main", b, "static ", [.named "m" "Machine *", .named "main" "RsSpan"],
    .block
      [
        .declare [{ name := "frames", ty := "ReturnFrame[255]", bound := some "MAX_ROUTINES" }],
        .declare [.named "shadow" "RegisterShadow"],
        .declare [.initialized "d" "Deques *" (.load (.arrow "deques" "Deques *" (.load m)))],
        .declare [.initialized "pages" "RsPageReads *" (.convert .unqual "RsPageReads *"
          (.arrow "pages" "RsPageReads *const" (.load (.arrow "v" "const RsVerifier *" (.load m)))))],
        .eval
          (.op "=" "ReturnFrame *" (.arrow "frames" "ReturnFrame *" (.load d))
            (.convert .array "ReturnFrame *" returns)),
        .eval
          (.op "=" "RegisterShadow *" (.arrow "shadow" "RegisterShadow *" (.load d))
            (.unary "&" "RegisterShadow *" shadow)),
        .declare [.named "s" "WalkState"],
        .eval (.call "void" callStartWalk [.unary "&" "WalkState *" s, .load main]),
        .whileLoop .yes
          (.block
            [
              .branch
                (.op "&&" i
                  (.op "&&" i (.load (.arrow "call_count" u (.load d)))
                    (.op "==" i (.load (.dot "pos" sz (.dot "reader" "Reader" s)))
                      (.load (.dot "len" sz (.dot "bytes" "RsSpan" (.dot "reader" "Reader" s))))))
                  (.op "==" i (.load (.dot "depth" u s))
                    (.convert .integral u
                      (.load
                        (.dot "depth" w8
                          (.index "ReturnFrame" (.load (.arrow "frames" "ReturnFrame *" (.load d)))
                            (.op "-" u (.load (.arrow "call_count" u (.load d)))
                              (.convert .integral u (.num 1 i)))))))))
                (.block
                  [
                    .declare
                      [
                        .initialized "saved" "const ReturnFrame *"
                          (.convert .noop "const ReturnFrame *"
                            (.unary "&" "ReturnFrame *"
                              (.index "ReturnFrame"
                                (.load (.arrow "frames" "ReturnFrame *" (.load d)))
                                (.unary "--" u (.arrow "call_count" u (.load d))))))],
                    .eval (ProgramReader.resume (.load m)
                      (.unary "&" "Reader *" (.dot "reader" "Reader" s)) (.load saved)),
                    .branch (.unary "!" i (.load (.arrow "call_count" u (.load d))))
                      (.eval
                        (.op "=" w16 (.arrow "dirty" w16 (.load d))
                          (.op "=" w16 (.arrow "preserve" w16 (.load d))
                            (.convert .integral w16 (.num 0 i))))) .absent,
                    .branch (.convert .unqual b (.arrow "batch" "const bool" (.load saved)))
                      (.block [pageGuard m s true,
                    .branch
                        (.op "!=" i
                          (.convert .integral u
                            (.call "Outcome" callBatchVisit
                              [
                                .load m,
                                .unary "&" "WalkState *" s,
                                .convert .integral u (.hex 0x5d i),
                                .convert .truth b .no,
                                .convert .truth b .yes]))
                          (.convert .integral u (.enumVal "COMPLETE")))
                      (.ret (.convert .truth b .no)) .absent]) .absent])
                (.block
                  [
                    pageGuard m s false,
                    .declare
                      [
                        .initialized "status" "Outcome"
                          (.call "Outcome" callWalkStep
                            [.load m, .convert .truth b .no, .unary "&" "WalkState *" s])],
                    .branch
                      (.op "!=" i (.convert .integral u (.load status))
                        (.convert .integral u (.enumVal "WALK_MORE")))
                      (.ret
                        (.convert .truth b
                          (.op "==" i (.convert .integral u (.load status))
                            (.convert .integral u (.enumVal "COMPLETE")))))
                      .absent])])]⟩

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

def DirectoryRules.layoutWith (directory : DirectoryRules) (rules : BatchRules) : Program :=
  let m : Expr := (.param "m" "Machine *")
  let r : Expr := (.param "r" "Reader *")
  let count : Expr := (.var "count" u)
  let header : Expr := .var "header" "RsDirectoryHeader"
  let d : Expr := (.var "d" "Deques *")
  let size : Expr := (.param "size" "unsigned int *")
  let vI : Expr := (.var "i" w32)
  let code : Expr := (.var "code" w32)
  let cap : Expr := (.var "cap" w32)
  let cursors : Expr := (.var "cursors" u)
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
              (.declare [(.initialized "cursors" u (.op ">>" w32 (.load code) (.num 12 i)))]),
              (.eval (.update "&=" w32 w32 code (.convert .integral w32 (.hex 0xfff i)))),
              (.branch
                (.op ">" i
                  (.load cursors)
                  (.op "-" u
                    (.convert .integral u (.num rules.maxCursors i))
                    (.load (.arrow "cursor_count" u (.load d)))))
                (.ret (.convert .truth b .no))
                .absent),
              (.eval
                (.call "void *" callMemset
                  [
                    (.convert .bit "void *"
                      (.op "+" "uint8_t *"
                        (.convert .array "uint8_t *" (.arrow "cursor_banks" rules.bindingType (.load d)))
                        (.load (.arrow "cursor_count" u (.load d))))),
                    (.convert .integral i (.load vI)),
                    (.convert .integral "unsigned long" (.load cursors))])),
              (.eval (.update "+=" u u (.arrow "cursor_count" u (.load d)) (.load cursors))),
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

def DirectoryRules.layout (directory : DirectoryRules) := directory.layoutWith batchRules

def DirectoryRules.ranges (directory : DirectoryRules) : Program :=
  let idx : Expr := .var "i" u
  let count : Expr := .param "count" u
  let r : Expr := .param "r" "Reader *"
  let field := Expr.var "field" w32
  let ext := Expr.var "ext" w8
  let results := Expr.var "results" i
  let mask := Expr.var "mask" i
  let defn := Expr.index "DequeRoutine" (.load (.param "defs" "DequeRoutine *")) (.load idx)
  let arity := Expr.dot "arity" w8 defn
  let returns := Expr.dot "return_mask" w16 defn
  let small := fun (x : Expr) => Expr.convert .integral i (.load x)
  let digit := fun (n : Nat) => Expr.convert .integral w32 (.num n)
  let read := fun (x : Expr) => Expr.unary "!" i
    (.call b callRsByte [.load r,.unary "&" "uint8_t *" x])
  let fail := Stmt.ret (.convert .truth b .no)
  let store := fun (x : Expr) => Stmt.eval (.op "=" w16 returns (.convert .integral w16 x))
  let defs : Expr := .param "defs" "DequeRoutine *"
  ⟨"rs_directory_ranges", b, "static inline ", [.named "r" "Reader *", .named "defs" "DequeRoutine *", .named "count" u],
    .block
      [
        .forLoop (.declare [.initialized "i" u (.convert .integral u (.num directory.first i))])
          (.op "<" i (.load idx) (.load count)) (.unary "++" u idx)
          (.block
            [
              .declare [.named "field" w32],
              .branch (.op "||" i
                (.unary "!" i (.call b callRsUleb32 [.load r, .unary "&" "uint32_t *" field]))
                (.group (.op "&&" i (.unary "!" i (.load idx))
                  (.op "<" i (.load field) (digit 16))))) fail .absent,
              .eval (.op "=" sz (.dot "len" sz (.dot "body" "RsSpan" defn))
                (.convert .integral sz (.op "/" w32 (.load field) (digit 16)))),
              .eval (.op "=" w8 arity (.convert .integral w8 (.op "%" w32 (.load field) (digit 16)))),
              store (.num 0),
              .branch (.op "==" i (small arity) (.num 15)) (.block [
                .declare [.named "ext" w8],
                .branch (.op "||" i (read ext) (.op "<" i (small ext) (.num 15))) fail .absent,
                .eval (.op "=" w8 arity (.convert .integral w8 (.op "%" i (small ext) (.num 16)))),
                .declare [.initialized "results" i (.op "/" i (small ext) (.num 16))],
                .branch (.op "<" i (.load results) (.num 15))
                  (store (.op "-" i (.group (.op "<<" i (.num 1) (.load results))) (.num 1)))
                  (.block [
                    .declare [.named "lo" w8, .named "hi" w8],
                    .branch (.op "||" i (read (.var "lo" w8)) (read (.var "hi" w8))) fail .absent,
                    .declare [.initialized "mask" i (.op "+" i (small (.var "lo" w8))
                      (.op "*" i (.num 256) (small (.var "hi" w8))))],
                    .branch (.op "||" i (.op ">=" i (.load mask) (.num 32768))
                      (.group (.op "&&" i (.op "!=" i (.load mask) (.num 32767))
                        (.unary "!" i (.group (.op "&" i (.load mask)
                          (.group (.op "+" i (.load mask) (.num 1))))))))) fail .absent,
                    store (.load mask)])]) .absent]),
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

/-- Generate the same directory and definition scan for the co-signer
and the execution path. Only the return value on termination differs. -/
private def BatchRules.preflight (rules : BatchRules) (scanOnly : Bool) : List Stmt :=
  let failure := if scanOnly then Stmt.ret (.enumVal "RS_SCAN_INVALID")
    else Stmt.ret (.convert .truth b .no)
  let stop := fun (outcome : Expr) =>
    let marker := Expr.op "==" i (.convert .integral u (.load outcome))
      (.convert .integral u (.enumVal "SUCCESS_MARKER"))
    Stmt.ret (if scanOnly then .cond i marker (.enumVal "RS_SCAN_SUCCESS") (.enumVal "RS_SCAN_INVALID")
      else .convert .truth b marker)
  let program : Expr := (.param "program" "RsSpan")
  let m : Expr := (.param "m" "Machine *")
  let d : Expr := (.var "d" "Deques")
  let reader : Expr := (.var "reader" "Reader")
  let idx := Expr.var "i" u
  let routine := Expr.var "routine" "Outcome"
  let defs : Expr := (.var "defs" directory.routineType)
  let copyDepth := fun (name : String) =>
    let depth := fun (j : Expr) =>
      Expr.dot name u (.index "DequeRoutine" (.convert .array "DequeRoutine *" defs) j)
    Stmt.eval (.op "=" u (depth (.load idx))
      (.load (depth (.op "-" u (.load idx) (.convert .integral u (.num 1))))))
  let main : Expr := (.var "main" "RsSpan")
  let status : Expr := (.var "status" "Outcome")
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
                  (.zero "uint32_t *"),
                  (.zero "const DequeRoutine *"),
                  (.zero "uint8_t *"),
                  (.zero rules.bindingType),
                  (.zero u),
                  (.zero "ReturnFrame *"),
                  (.zero "RegisterShadow *"),
                  (.zero w16),
                  (.zero w16)]))]),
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
                  .unary "&" "RsSpan *" main]))) failure .absent,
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
                (.block [copyDepth "repeats", copyDepth "conditionals", .next]) .absent,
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
                (stop routine) .absent]),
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
          (stop status) .absent)]

def scanDecoded : Program :=
  ⟨"rs_scan_decoded", i, "static ", [.named "m" "Machine *", .named "program" "RsSpan"],
    .block (batchRules.preflight true ++ [.ret (.enumVal "RS_SCAN_COMPLETE")])⟩

def BatchRules.run (rules : BatchRules) : Program :=
  let m := Expr.param "m" "Machine *"
  let d := Expr.var "d" "Deques"
  let main := Expr.var "main" "RsSpan"
  let cursorBytes : Expr := (.var "cursor_bytes" sz)
  let w : Expr := (.var "w" "RsWorkspace *")
  let size : Expr := (.var "size" sz)
  let reserve : Expr := (.var "reserve" sz)
  let owned : Expr := (.var "owned" "uint8_t *")
  let storage : Expr := (.var "storage" "uint8_t *")
  let ok : Expr := (.var "ok" b)
  ⟨"run_deque_program", b, "static ", [(.named "m" "Machine *"), (.named "program" "RsSpan")],
    .block (rules.preflight false ++ [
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
        (.comment "Reuse the reserved bytes after the registers when the arena fits."),
        (.declare
          [
            (.initialized "cursor_bytes" sz
              (.op "*" "unsigned long"
                (.sizeOfTy rules.cursorType)
                (.convert .integral "unsigned long" (.load (.dot "cursor_count" u d)))))]),
        (.declare [(.initialized "size" sz (.convert .integral sz (.load (.dot "bank_bytes" u d))))]),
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
        (.eval
          (.op "=" "uint32_t *" (.dot "ages" "uint32_t *" d)
            (.convert .array "uint32_t *" (.arrow "ages" "uint32_t[255]" (.load w))))),
        (.branch
          (.load cursorBytes)
          (.eval
            (.call "void *" callMemset
              [
                (.convert .bit "void *" (.load (.dot "ages" "uint32_t *" d))),
                (.num rules.clearByte i),
                (.load cursorBytes)]))
          .absent),
        (.eval (.op "=" "uint8_t *" (.dot "arena" "uint8_t *" d) (.load storage))),
        (.declare
          [
            (.initialized "ok" b
              (.convert .truth b
                (.op "&&" i
                  (.convert .integral i (.call b callRunDequeMain [.load m,.load main]))
                  (.op "==" i
                    (.load (.dot "pos" sz (.arrow "stream" "Reader" (.load m))))
                    (.load
                      (.dot "len" sz (.dot "bytes" "RsSpan" (.arrow "stream" "Reader" (.load m)))))))))]),
        (.eval (.call "void" callFree [(.convert .bit "void *" (.load owned))])),
        (.ret (.load ok))])⟩

def runDequeProgram := batchRules.run

def programs := [
  callDequeRoutine,
  batchRules.argument,
  batchRules.visit,
  batchRules.frame,
  scanDequeRoutine,
  directory.layout,
  directory.ranges,
  runDequeProgram, pageRead, scanDecoded]

def sourcePrograms := programs.filter (·.name != directory.ranges.name)

end RegScript.RestrictedC.Verifier.Batch
