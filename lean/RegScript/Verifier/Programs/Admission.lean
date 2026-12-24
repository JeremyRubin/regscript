import RegScript.Verifier.IR

/-! Transaction reservation has a checked input loop and an ordered
settlement. The header reader resolves the default sentinel to an absent
declaration. Zero is an explicit amount. -/
namespace RegScript.RestrictedC.Verifier.Reservation

inductive Settlement where
  | resetIfAbsent (amount : Nat)
  | rejectOverdraft
  | debit
  | storeTicks

structure Driver where
  initialTotal : Nat
  initiallySeen : Bool
  markSeen : Bool
  defaultBase : Nat
  settlement : List Settlement

def driver : Driver where
  initialTotal := 0
  initiallySeen := false
  markSeen := true
  defaultBase := 164
  settlement := [.resetIfAbsent 0, .rejectOverdraft, .debit, .storeTicks]

private def blockPtr := Expr.param "block_remaining_cu" "uint32_t *"
private def ticksPtr := Expr.param "transaction_ticks" "uint32_t *"
private def remaining := Expr.unary "*" w32 (.load blockPtr)
private def inputs := Expr.param "inputs" "const RsComputeInput *"
private def count := Expr.param "count" sz
private def index := Expr.var "i" sz
private def input := Expr.index "const RsComputeInput" (.load inputs) (.load index)
private def physical := Expr.var "physical" sz
private def contribution := Expr.var "contribution" w32
private def total := Expr.var "total" w32
private def participating := Expr.var "participating" b
private def limit := Expr.convert .integral w32 (.enumVal "RS_BLOCK_COMPUTE_LIMIT")
private def maxWitness := Expr.convert .integral sz (.enumVal "RS_MAX_WITNESS")
private def boolean (value : Bool) := Expr.convert .truth b (if value then .yes else .no)
private def word (n : Nat) := Expr.convert .integral w32 (.num n i)
private def reject (test : Expr) := Stmt.branch test (.ret (boolean false)) .absent

private def Settlement.stmt : Settlement → Stmt
  | .resetIfAbsent amount =>
    .branch (.unary "!" i (.load participating)) (.eval (.op "=" w32 total (word amount))) .absent
  | .rejectOverdraft => reject (.op ">" i (.load total) (.load remaining))
  | .debit => .eval (.update "-=" w32 w32 remaining (.load total))
  | .storeTicks =>
    .eval (.op "=" w32 (.unary "*" w32 (.load ticksPtr))
      (.op "*" w32 (.convert .integral w32 (.enumVal "RS_TICKS_PER_CU")) (.load total)))

private def Driver.readInput (d : Driver) : Stmt :=
  let ptr := Expr.convert .unqual "const RsSpan *" (.dot "program" "const RsSpan *const" input)
  let program := Expr.var "program" "RsSpan"
  let length := Expr.load (.dot "len" sz program)
  let header := Expr.convert .function "_Bool (*)(Reader *, RsDirectoryHeader *)"
    (.fn "rs_directory_header" "_Bool (Reader *, RsDirectoryHeader *)")
  .branch ptr (.block [
    .eval (.op "=" b participating (boolean d.markSeen)),
    .declare [.initialized "program" "RsSpan" (.convert .unqual "RsSpan" (.unary "*" "const RsSpan" ptr))],
    reject (.op "||" i
      (.op "||" i (.unary "!" i (.load (.dot "data" "const uint8_t *" program))) (.op ">" i length maxWitness))
      (.op ">" i length (.op "*" sz (.convert .integral sz (.num 16 i)) (.load physical)))),
    .declare [.initialized "r" "Reader" (.init "Reader" [.load program, .convert .integral sz (.num 0 i)])],
    .declare [.named "header" "RsDirectoryHeader"],
    reject (.unary "!" i (.call b header [
      .unary "&" "Reader *" (.var "r" "Reader"),
      .unary "&" "RsDirectoryHeader *" (.var "header" "RsDirectoryHeader")])),
    .eval (.op "=" w32 contribution
      (.load (.dot "contribution" w32 (.var "header" "RsDirectoryHeader"))))]) .absent

private def Driver.loop (d : Driver) : Stmt :=
  let amount := Expr.cond u (.op "==" i (.load contribution) (.maxVal 32))
    (.op "+" u (.num d.defaultBase u) (.cast .integral w32 (.load physical))) (.load contribution)
  .forLoop (.declare [.initialized "i" sz (.convert .integral sz (.num 0 i))])
    (.op "<" i (.load index) (.load count)) (.unary "++" sz index) (.block [
      .declare [.initialized "physical" sz (.convert .unqual sz (.dot "physical_witness_bytes" "const size_t" input))],
      reject (.op ">" i (.load physical) maxWitness),
      .declare [.initialized "contribution" w32 (.maxVal 32)],
      d.readInput,
      .comment "Stop adding after the cap is crossed. A transaction with only default-only inputs still has zero reservation.",
      .branch (.op "<=" i (.load total) limit) (.eval (.update "+=" w32 u total amount)) .absent])

def Driver.program (d : Driver) : Program :=
  let invalid := Expr.op "||" i
    (.op "||" i (.unary "!" i (.load blockPtr)) (.unary "!" i (.load ticksPtr)))
    (.group (.op "&&" i (.unary "!" i (.load inputs)) (.load count)))
  ⟨"rs_reserve_transaction", b, "", [
    .named "block_remaining_cu" "uint32_t *", .named "inputs" "const RsComputeInput *",
    .named "count" sz, .named "transaction_ticks" "uint32_t *"],
    .block ([
      reject (.op "||" i invalid (.op ">" i (.load remaining) limit)),
      .declare [.initialized "total" w32 (word d.initialTotal)],
      .declare [.initialized "participating" b (boolean d.initiallySeen)],
      d.loop] ++ d.settlement.map Settlement.stmt ++ [.ret (boolean true)])⟩

end RegScript.RestrictedC.Verifier.Reservation
