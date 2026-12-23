import RegScript.Verifier.Source.Policy
import RegScript.CSource.Dispatch.Switch

namespace RegScript.CSource.ReleaseRoute

/-- The effects selected by the production rs_policy_op switch after the
header has handled IF and upgrade markers. -/
inductive Arm where
  | literal | boundary | arithmetic | byteop | hash | equal | binaryTruth | unaryTruth
  | size | move | depth | stackAt | toAlt | fromAlt | timelock | reserved
  | loadCurve | schnorr | reject
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Operations that share a live switch arm and test the kind again.
The label names the operand in the typed C expression. -/
inductive Test where
  | constant | conjunction | verify | negate

private def Test.label : Test → String
  | .constant => "P_CONST"
  | .conjunction => "P_BOOLAND"
  | .verify => "P_VERIFY"
  | .negate => "P_NOT"

def Test.wire : Test → UInt8
  | .constant => 0x00
  | .conjunction => 0x08
  | .verify => 0x13
  | .negate => 0x0a

open RestrictedC.Verifier

open Dispatch

private def m : Expr := .load (.param "m" "Machine *")
private def r : Expr := .load (.param "r" "Reader *")
private def kind : Expr := .load (.param "kind" u)
private def dst : Expr := .load (.param "dst" u)
private def left : Expr := .var "a" "RsSpan"
private def right : Expr := .var "b" "RsSpan"
private def n : Expr := .var "n" w64
private def value : Expr := .var "value" b
private def input : Expr := .load (.var "input" "Reader *")

private def invoke (name : String) (args : List Expr) (result := b) : Expr :=
  let signature := if name == "memcmp" then "const void *, const void *, unsigned long"
    else String.intercalate ", " (args.map Expr.ty)
  .call result (.convert .function (result ++ " (*)(" ++ signature ++ ")")
    (.fn name (result ++ " (" ++ signature ++ ")"))) args

private def neg (x : Expr) := Expr.unary "!" i x
private def intVal (x : Expr) := Expr.convert .integral i x
private def boolVal (x : Expr) := Expr.convert .truth b x
private def length (x : Expr) := Expr.load (.dot "len" sz x)
private def data (x : Expr) := Expr.convert .bit "const void *" (.load (.dot "data" "const uint8_t *" x))
private def isOp (name : String) := Expr.op "==" i kind (.convert .integral u (.enumVal name))
private def address (x : Expr) := Expr.unary "&" (x.ty ++ " *") x
private def operand (x : Expr) := invoke "rs_operand" [m,r,address x]
private def put (x : Expr) := invoke "rs_write_value" [m,dst,.load x]
private def putBool (x : Expr) := Stmt.ret (invoke "put_bool" [m,dst,x])
private def putWord (x : Expr) := invoke "write_word" [m,dst,.convert .integral w64 x]
private def debit (x : Expr) := invoke "debit" [m,invoke "units" [x,.convert .integral sz (.num 8)] sz]
private def rejectStmt := Stmt.ret (boolVal .no)
private def guardFail (cond : Expr) := Stmt.branch cond rejectStmt .absent
private def failedPair := Expr.op "||" i (neg (operand left)) (neg (operand right))
private def deques := Expr.load (.arrow "deques" "Deques *" m)
private def truth (x : Expr) := invoke "truth"
  [.load x, boolVal (.op "!=" i deques (.convert .bit "Deques *" .null))]
private def truthPair (op : String) := Expr.op op i (intVal (truth left)) (intVal (truth right))
private def chain (first : Expr) (rest : List Expr) :=
  Stmt.ret (boolVal (rest.foldl (fun acc x => .op "&&" i acc (intVal x)) (intVal first)))
private def readSize := Expr.cast .integral sz (.load n)

/-- Exact straight-line effects for each release action. In particular a
different operand, short-circuit order, charge, guard or terminal return
requires a new projection proof. -/
private def Arm.code : Arm → List Stmt
  | .literal =>
    let src := Expr.cond "Reader *" (isOp Test.constant.label) r (.unary "&" "Reader *" (.arrow "stream" "Reader" m))
    let start := Expr.op "&&" i (intVal (invoke "rs_compact" [input,address n]))
      (.op "<=" i (.load n) (.convert .integral w64 (.num 520)))
    let paid := Expr.op "&&" i start (intVal (debit readSize))
    let taken := Expr.op "&&" i paid (intVal (invoke "rs_take" [input,readSize,address left]))
    [.block [.declare [.initialized "input" "Reader *" src],
      .ret (boolVal (.op "&&" i taken (intVal (put left))))]]
  | .boundary => [.ret (invoke "word_boundary" [m,r,kind,dst])]
  | .arithmetic => [.ret (invoke "arithmetic" [m,r,kind,dst])]
  | .byteop => [.ret (invoke "byteop" [m,r,kind,dst])]
  | .hash => [chain (operand left) [invoke "rs_policy_hash" [m,kind,.load left,dst]]]
  | .equal =>
    let a := length left
    let bLen := length right
    let charge := debit (.cond sz (.op ">" i a bLen) a bLen)
    let same := neg (invoke "memcmp" [data left,data right,a] i)
    [guardFail failedPair, guardFail (neg charge),
      putBool (boolVal (.op "&&" i (.op "==" i a bLen) (.group (.op "||" i (neg a) same))))]
  | .binaryTruth =>
    [guardFail (.op "||" i failedPair (neg (debit (.op "+" sz (length left) (length right))))),
     .eval (.op "=" b value (boolVal (.cond i (isOp Test.conjunction.label) (truthPair "&&") (truthPair "||")))),
     putBool (.load value)]
  | .unaryTruth =>
    [guardFail (.op "||" i (neg (operand left)) (neg (debit (length left)))),
     .eval (.op "=" b value (truth left)), .branch (isOp Test.verify.label) (.ret (.load value)) .absent,
     putBool (boolVal (.cond i (isOp Test.negate.label) (neg (.load value)) (intVal (.load value))))]
  | .size =>
    let pos := Expr.arrow "pos" sz r
    let bytes := Expr.arrow "bytes" "RsSpan" r
    let available := Expr.op "<" i (.load pos) (length bytes)
    let selector := Expr.index "const uint8_t" (.load (.dot "data" "const uint8_t *" bytes)) (.load pos)
    let program := Expr.op "==" i (intVal (.convert .unqual w8 selector)) (.hex 0x0f)
    [.branch (.op "&&" i (.op "&&" i deques available) program)
       (.block [.eval (.unary "++" sz pos), .ret (putWord (.load (.arrow "program_length" sz m)))]) .absent,
     chain (operand left) [putWord (length left)]]
  | .move => [chain (operand left) [debit (length left),put left]]
  | .depth => [guardFail (.load (.arrow "deques" "Deques *" m)),
      .ret (putWord (.load (.arrow "main_count" w16 m)))]
  | .stackAt =>
    [guardFail (.op "||" i (neg (invoke "numeric_operand" [m,r,address n]))
       (.op ">" i (.load n) (.convert .integral w64 (.maxVal 0)))),
     chain (invoke "rs_stack_at" [m,readSize,boolVal (isOp "P_TAKE"),address right]) [put right]]
  | .toAlt => [chain (operand left) [debit (length left),invoke "rs_alt_push" [m,.load left]]]
  | .fromAlt => [chain (invoke "rs_alt_pop" [m,address left]) [debit (length left),put left]]
  | .timelock => [chain (operand left)
      [invoke "timelock" [.load (.arrow "v" "const RsVerifier *" m),kind,.load left]]]
  | .reserved => [.ret (invoke "rs_take" [r,.convert .integral sz (.num 1),address left])]
  | .loadCurve => [.ret (invoke "load_curve" [m,r])]
  | .schnorr => [.ret (invoke "schnorr" [m,r,dst])]
  | .reject => [rejectStmt]

local elab "policyArms!" : term => do
  return Lean.toExpr (← readArms "policy.c" "rs_policy_op"
    [.literal, .boundary, .arithmetic, .byteop, .hash, .equal, .binaryTruth,
     .unaryTruth, .size, .move, .depth, .stackAt, .toAlt, .fromAlt, .timelock,
     .reserved, .loadCurve, .schnorr] Arm.code)

private def arms : Arms Arm := policyArms!

private def body (table : Arms Arm) : Stmt := .block [
    .declare [.named "a" "RsSpan", .named "b" "RsSpan"],
    .declare [.named "n" w64], .declare [.named "value" b],
    switchBody kind table Arm.code]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem switch_projection : Recovered Policy.rsPolicyOp "rs_policy_op" "kind" (body arms) := by
  refine ⟨rfl, ?_⟩
  rw [lookup_eq]
  rfl

private def table : Table Policy.rsPolicyOp "rs_policy_op" "kind" body := ⟨arms, switch_projection⟩

def labelValue (name : String) : Option Nat :=
  (table.arms.flatMap Prod.fst).lookup name

/-- Compare against the enum value imported from policy.c, even when
two kinds reach the same case body. Do not narrow the C constant. -/
def Test.matchesKind (test : Test) (op : UInt8) : Bool :=
  some op.toNat == labelValue test.label

theorem Test.label_value (test : Test) :
    labelValue test.label = some test.wire.toNat := by
  cases test <;> rfl

theorem Test.matches_eq (test : Test) (op : UInt8) :
    test.matchesKind op = (op == test.wire) := by
  apply Bool.eq_iff_iff.mpr
  simp [matchesKind,label_value,UInt8.toNat_inj]

def route (kind : UInt8) : Arm := (table.select kind.toNat).getD .reject

def wireArm (kind : UInt8) : Arm := match kind.toNat with
  | 0x00 | 0x01 => .literal
  | 0x2a | 0x2b | 0x2c | 0x2d | 0x2e => .boundary
  | 0x04 | 0x05 | 0x06 | 0x07 | 0x20 => .arithmetic
  | 0x25 | 0x26 | 0x27 | 0x28 | 0x29 => .byteop
  | 0x0c | 0x0d | 0x0e | 0x0f => .hash
  | 0x02 => .equal
  | 0x08 | 0x09 => .binaryTruth
  | 0x03 | 0x0a | 0x13 => .unaryTruth
  | 0x0b => .size
  | 0x15 => .move
  | 0x16 => .depth
  | 0x17 | 0x18 => .stackAt
  | 0x19 => .toAlt
  | 0x1a => .fromAlt
  | 0x11 | 0x1c | 0x12 | 0x1d => .timelock
  | 0x1e | 0x1f => .reserved
  | 0x23 => .loadCurve
  | 0x24 => .schnorr
  | _ => .reject

theorem route_eq (kind : UInt8) : route kind = wireArm kind := by
  have all : ∀ i : Fin 256, route i.val.toUInt8 = wireArm i.val.toUInt8 := by decide +kernel
  simpa using all ⟨kind.toNat, kind.toNat_lt⟩

end RegScript.CSource.ReleaseRoute
