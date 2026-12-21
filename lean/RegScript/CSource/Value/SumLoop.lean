import RegScript.CSource.Memory.Counted
import RegScript.CSource.Value.Sum
import RegScript.CSource.Value.WriteProgram

namespace RegScript.CSource.SumLoop
open RestrictedC.Verifier Clang

structure Body where
  tests : Expr
  init : Stmt
  loop : Stmt
  result : Stmt

private def read (p : Program) : Option Body := do
  let [⟨"m","Machine *",none,none,false⟩,⟨"r","Reader *",none,none,false⟩,
      ⟨"dst","unsigned int",none,none,false⟩] := p.params | none
  let .block [.declare [⟨"value","RsSpan",none,none,false⟩],
      .declare [⟨"pivot","uint8_t",none,none,false⟩,⟨"width","uint8_t",none,none,false⟩],
      .branch tests (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
      init,loop,result] := p.body | none
  return ⟨tests,init,loop,result⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem imported : Clang.read Value.importedSumAbs = Dispatch.lookup "sum_abs" :=
  Release.value_read _ (List.getElem_mem (l := Release.value) (n := 7) (by decide))

def code : Body := ((Dispatch.lookup "sum_abs").bind read).get (by
  rw [← imported]
  rfl)

/-- Evaluate only the selected subtraction. Both the pivot promotion
and the arithmetic take place at the type of unsigned int. -/
private def eval (x : UInt32) (pivot : UInt8) : Expr → Option UInt32
  | .load (.var "x" "unsigned int") => some x
  | .convert .integral "unsigned int" (.load (.var "pivot" "uint8_t")) => some pivot.toUInt32
  | .op "-" "unsigned int" a b => do return (← eval x pivot a) - (← eval x pivot b)
  | .cond "unsigned int" (.op ">=" "int" a b) high low => do
    if (← eval x pivot a) ≥ (← eval x pivot b) then eval x pivot high else eval x pivot low
  | _ => none

private def update (v : Bytes) (pivot : UInt8) (rhs : Expr) (j word : UInt64) : Option UInt64 := do
  let x ← v[j.toNat]?
  let term ← eval x.toUInt32 pivot rhs
  return (word.toUInt32 + term).toUInt64

private def body (v : Bytes) (pivot : UInt8) : Stmt → UInt64 → UInt64 → Option UInt64
  | .block [.declare [⟨"x","unsigned int",some (.convert .integral "unsigned int"
      (.convert .unqual "uint8_t" (.index "const uint8_t"
        (.load (.dot "data" "const uint8_t *" (.var "value" "RsSpan")))
        (.load (.var "i" "size_t"))))),none,false⟩],
      .eval (.update "+=" "unsigned int" "unsigned int" (.var "sum" "unsigned int") rhs)] =>
    update v pivot rhs
  | _ => fun _ _ => none

/-- Counted carries a 64-bit word. Every write to sum, including
the initializer, stores the zero extension of a 32-bit result. -/
def accumulate (p : Body) (v : Bytes) (pivot : UInt8) : Option UInt64 := do
  let .declare [⟨"sum","unsigned int",some (.convert .integral "unsigned int" (.num n "int")),
      none,false⟩] := p.init | none
  let .forLoop (.declare [⟨"i","size_t",some (.convert .integral "size_t" (.num start "int")),
      none,false⟩])
      (.op "<" "int" (.load (.var "i" "size_t"))
        (.load (.dot "len" "size_t" (.var "value" "RsSpan"))))
      (.unary "++" "size_t" (.var "i" "size_t")) step := p.loop | none
  guard (n < 2^31 ∧ start < 2^31)
  Counted.loop (Counted.test v.length) (body v pivot step) Counted.inc
    start.toUInt64 n.toUInt32.toUInt64 v.length

private def plus (pivot : UInt8) (word : UInt64) (x : UInt8) :=
  (word.toUInt32 + VM.absTerm x pivot).toUInt64

private theorem loaded (v : Bytes) (pivot : UInt8) (j word : UInt64) (h : j.toNat < v.length) :
    update v pivot ValueSum.program.term.expr j word = some (plus pivot word v[j.toNat]) := by
  rw [update,List.getElem?_eq_getElem h]
  have term (x : UInt8) : eval x.toUInt32 pivot ValueSum.program.term.expr =
      some (VM.absTerm x pivot) := by
    change (if pivot.toUInt32 ≤ x.toUInt32 then some (x.toUInt32 - pivot.toUInt32)
      else some (pivot.toUInt32 - x.toUInt32)) = _
    unfold VM.absTerm
    split <;> rfl
  simp only [bind,Option.bind_some,term]
  rfl

private theorem folded (v : Bytes) (pivot : UInt8) (seed : UInt32) :
    v.foldl (plus pivot) seed.toUInt64 =
      (v.foldl (fun n x => n + VM.absTerm x pivot) seed).toUInt64 := by
  induction v generalizing seed with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,plus,UInt32.toUInt32_toUInt64,ih]

theorem accumulate_eq (v : Bytes) (pivot : UInt8) (size : v.length < 2^64) :
    accumulate code v pivot = some (BaseValue.sumLoop v pivot).toUInt64 := by
  change Counted.loop (Counted.test v.length) (update v pivot ValueSum.program.term.expr)
    Counted.inc 0 0 v.length = _
  rw [Counted.fold v size _ _ (loaded v pivot),BaseValue.sumLoop,ValueSum.distance,ValueSum.initial]
  exact congrArg some (folded v pivot 0)

/-- The outer option detects an unsupported call or an invalid load.
A normal false return from write_uint leaves the inner option empty. -/
def checked (p : Body) (v : Bytes) (pivot width : UInt8) (buf : Bytes) :
    Option (Option Bytes) := do
  let sum ← accumulate p v pivot
  let .ret (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, unsigned int, uint64_t, unsigned int)"
        (.fn "write_uint" "_Bool (Machine *, unsigned int, uint64_t, unsigned int)"))
      [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),
       .convert .integral "uint64_t" (.load (.var "sum" "unsigned int")),
       .convert .integral "unsigned int" (.load (.var "width" "uint8_t"))]) := p.result | none
  (Dispatch.lookup "write_uint").bind (WordStore.checked sum width buf)

theorem checked_eq (v : Bytes) (pivot width : UInt8) (buf : Bytes)
    (size : v.length ≤ 64) (room : buf.length = 8) :
    checked code v pivot width buf =
      some (WordStore.serialize (BaseValue.sumLoop v pivot).toUInt64 width) := by
  rw [checked,accumulate_eq v pivot (by omega)]
  change (Dispatch.lookup "write_uint").bind
    (WordStore.checked (BaseValue.sumLoop v pivot).toUInt64 width buf) = _
  rw [← WordStore.programs.1,WordStore.write_uint _ _ buf room,WordStore.serialize_eq]

end RegScript.CSource.SumLoop
