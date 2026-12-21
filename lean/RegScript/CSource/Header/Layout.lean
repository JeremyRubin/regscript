import RegScript.CSource.Walk.Evaluation
import RegScript.CSource.Header.Calls
import RegScript.CSource.Header.Operands

namespace RegScript.CSource.HeaderLayout
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall
open Step (Layout)

set_option maxRecDepth 8192

/-- The site comparison uses the position before the header fetch.
The conditional increment and the saved repeat base use different
points in the sequence of layout stores. -/
structure Plan where
  back : UInt64
  selectOnEqual : Bool
  incrementOnRepeat : Bool
  select : Layout → UInt64
  save : Layout → UInt64

private def layoutArg : Expr → Bool
  | .load (.param "layout" "Layout *") => true
  | _ => false

private def fetch : Stmt → Bool
  | .declare [⟨"header","uint8_t",some (.convert .unqual "uint8_t" (.index "const uint8_t"
      (.load (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" r)))
      (.post "++" "size_t" (.arrow "pos" "size_t" p)))),none,false⟩] =>
    reader r && reader p
  | _ => false

private def back : Stmt → Option UInt64
  | .declare [⟨"position","uint32_t",some (.cast .integral "uint32_t" (.op "-" "size_t"
      (.load (.arrow "pos" "size_t" p)) (.convert .integral "size_t" n))),none,false⟩] => do
    guard (reader p)
    return (← HeaderOperand.number n).toUInt64
  | _ => none

private def value : Expr → Option (Layout → UInt64)
  | .load (.arrow name "uint64_t" q) => do
    guard (layoutArg q)
    match name with
    | "next" => return Layout.next
    | "result" => return Layout.result
    | _ => none
  | _ => none

private def equal : String → Option Bool
  | "==" => some true
  | "!=" => some false
  | _ => none

private def repeatTest : Expr → Option Bool
  | .op op "int" (.load (.var "op" "unsigned int"))
      (.convert .integral "unsigned int" (.enumVal "OP_REPEAT")) => equal op
  | _ => none

private def update : Stmt → Option (Bool × Bool × (Layout → UInt64))
  | .branch layout (.block [
      .branch (.op op "int" (.load (.var "position" "uint32_t")) (.load (.arrow "offset" "uint32_t" a)))
        (.eval (.op "=" "uint64_t" (.arrow "result" "uint64_t" b) v)) .absent,
      .branch test (.eval (.unary "++" "uint64_t" (.arrow "next" "uint64_t" c))) .absent]) .absent => do
    guard (layoutArg layout && layoutArg a && layoutArg b && layoutArg c)
    return (← equal op,← repeatTest test,← value v)
  | _ => none

private def save : Stmt → Option (Layout → UInt64)
  | .branch layout (.block [
      .eval (.op "=" "uint64_t" (.index "uint64_t"
        (.convert .array "uint64_t *" (.arrow "repeat_start" "uint64_t[4]" a)) i) v),
      .eval (.op "=" "uint8_t" (.index "uint8_t"
        (.convert .array "uint8_t *" (.arrow "last_ordinal" "uint8_t[4]" b)) j) last)]) .absent => do
    guard (layoutArg layout && layoutArg a && layoutArg b && counter "loops" i &&
      counter "loops" j && byte "last_ordinal" last)
    value v
  | _ => none

/-- Dispatch checks the repeat predicate and the scanner supplies its
branch decision. Recover the separate counter test and the stores from
that same arm. Both saves precede the frame index increments. -/
def decode (a : HeaderArms.Arms) : Option Plan := do
  let .declare [⟨"r","Reader *",some (.unary "&" "Reader *" (.arrow "reader" "Reader" s)),none,false⟩]
    := a.readerDecl | none
  let .block [_,_,_,_,stores,depth,loops] := a.repeatBody | none
  guard (state s && fetch a.fetch && increment "depth" depth && increment "loops" loops)
  let (same,inc,get) ← update a.layout
  return ⟨← back a.position,same,inc,get,← save stores⟩

def Plan.count (p : Plan) (s : Step.State μ) (loop : Bool) : Layout :=
  let pos := (s.pos + 1 - p.back).toUInt32
  let l := s.layout
  {l with
    result := if (pos == l.offset) == p.selectOnEqual then p.select l else l.result
    next := if loop == p.incrementOnRepeat then l.next + 1 else l.next}

def Plan.record (p : Plan) (l : Layout) (j : Fin 4) (n : UInt8) : Layout :=
  {l with
    start := fun k => if k = j then some (p.save l) else l.start k
    count := fun k => if k = j then some n else l.count k}

def plan := (decode HeaderArms.arms).get (by rfl)

theorem decoded : decode HeaderArms.arms = some plan := (Option.some_get _).symm

theorem count_eq (s : Step.State μ) (loop : Bool) :
    plan.count s loop =
      {s.layout with
        result := if s.pos.toUInt32 = s.layout.offset then s.layout.next else s.layout.result
        next := if loop then s.layout.next else s.layout.next + 1} := by
  have back : plan.back = 1 := rfl
  have select : plan.select = Layout.next := rfl
  have same : plan.selectOnEqual = true := rfl
  have inc : plan.incrementOnRepeat = false := rfl
  cases loop <;> simp [Plan.count,back,select,same,inc]

theorem record_eq (l : Layout) (j : Fin 4) (n : UInt8) :
    plan.record l j n =
      {l with
        start := fun k => if k = j then some l.next else l.start k
        count := fun k => if k = j then some n else l.count k} := by rfl

end RegScript.CSource.HeaderLayout
