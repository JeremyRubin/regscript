import RegScript.CSource.Memory.Imports
import RegScript.Header
import RegScript.CSourceReaderCore

namespace RegScript.CSource.UlebIR
open RestrictedC.Verifier (Expr Stmt Program)

/-- The output pointer is a separate writable word. Record whether a
store occurred, even if the function eventually returns false. -/
structure State where
  value : UInt32
  stored : Option UInt32 := none
  returned : Option Bool := none

structure Reply where
  reader : Reader
  ok : Bool
  stored : Option UInt32

private def literal (n : Nat) : Option UInt32 :=
  if n < 2^31 then some n.toUInt32 else none

/-- Signed operands in this fragment are nonnegative int literals,
promoted bytes or their bitwise AND. Their comparisons agree with
unsigned comparison. A shift by the word width is undefined in C. -/
private def word (shift : UInt32) (byte : UInt8) (s : State) : Expr → Option UInt32
  | .num n "int" => literal n
  | .load (.var "shift" "unsigned int") => some shift
  | .load (.var "value" "uint32_t") => some s.value
  | .convert .integral "int" (.load (.var "byte" "uint8_t")) => some byte.toUInt32
  | .convert .integral "unsigned int" x | .cast .integral "uint32_t" x => word shift byte s x
  | .op "&" "int" x y => return (← word shift byte s x) &&& (← word shift byte s y)
  | .op "<<" "uint32_t" x y => do
    let a ← word shift byte s x
    let b ← word shift byte s y
    guard (b < 32)
    return a <<< b
  | _ => none

private def test (shift : UInt32) (byte : UInt8) (s : State) : Expr → Option Bool
  | .op "&&" "int" x y => do
    if ← test shift byte s x then test shift byte s y else return false
  | .op op "int" x y => do
    let a ← word shift byte s x
    let b ← word shift byte s y
    match op with
    | "==" => return a == b
    | "!=" => return a != b
    | "<" => return a < b
    | ">" => return a > b
    | _ => none
  | _ => none

private def result : Expr → Option Bool
  | .convert .truth "_Bool" (.num n "int") => return (← literal n) != 0
  | _ => none

mutual
  private def execute (shift : UInt32) (byte : UInt8) (s : State) : Stmt → Option State
    | .absent => some s
    | .block xs => sequence shift byte s xs
    | .ret e => return {s with returned := some (← result e)}
    | .branch c yes no => do
      if ← test shift byte s c then execute shift byte s yes else execute shift byte s no
    | .eval (.update "|=" "uint32_t" "uint32_t" (.var "value" "uint32_t") e) =>
      return {s with value := s.value ||| (← word shift byte s e)}
    | .eval (.op "=" "uint32_t" (.unary "*" "uint32_t" (.load (.param "out" "uint32_t *"))) e) =>
      return {s with stored := some (← word shift byte s e)}
    | _ => none

  def sequence (shift : UInt32) (byte : UInt8) (s : State) : List Stmt → Option State
    | [] => some s
    | x :: xs => do
      let next ← execute shift byte s x
      if next.returned.isSome then return next
      sequence shift byte next xs
end

structure Loop where
  initial : UInt32
  first : UInt32
  last : UInt32
  step : UInt32
  eof : Bool
  body : List Stmt
  exhausted : Bool

/-- Bind both call arguments and the counted loop. The byte may only
be read after a successful call. The remaining statements run in order. -/
def decode : Program → Option Loop
  | ⟨"rs_uleb32","_Bool","",[⟨"r","Reader *",none,none,false⟩,⟨"out","uint32_t *",none,none,false⟩],
     .block [.declare [⟨"value","uint32_t",some (.convert .integral "uint32_t" (.num v "int")),none,false⟩],
       .forLoop (.declare [⟨"shift","unsigned int",
           some (.convert .integral "unsigned int" (.num start "int")),none,false⟩])
         (.op "<=" "int" (.load (.var "shift" "unsigned int"))
           (.convert .integral "unsigned int" (.num last "int")))
         (.update "+=" "unsigned int" "unsigned int" (.var "shift" "unsigned int")
           (.convert .integral "unsigned int" (.num step "int")))
         (.block (.declare [⟨"byte","uint8_t",none,none,false⟩] ::
           .branch (.unary "!" "int" (.call "_Bool"
             (.convert .function "_Bool (*)(Reader *, uint8_t *)"
               (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
             [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var "byte" "uint8_t")]))
             (.ret eof) .absent :: rest)),
       .ret done]⟩ => do
    return ⟨← literal v,← literal start,← literal last,← literal step,← result eof,rest,← result done⟩
  | _ => none

/-- Check the loop condition even at zero fuel. An exhausted simulation
of a still-running program has no result, distinct from C rejection. -/
def Loop.run (p : Loop) (memory : Bytes) :
    Nat → UInt32 → State → Reader → Option Reply
  | fuel, shift, s, r => do
    if shift > p.last then return ⟨r,p.exhausted,s.stored⟩
    let left + 1 := fuel | none
    let (ok,next,b) ← Reader.load memory r 0
    if !ok then return ⟨next,p.eof,s.stored⟩
    let t ← sequence shift b s p.body
    if let some success := t.returned then return ⟨next,success,t.stored⟩
    p.run memory left (shift+p.step) t next

def run (memory : Bytes) (r : Reader) (fuel : Nat) (program : Program) : Option Reply := do
  let p ← decode program
  p.run memory fuel p.first ⟨p.initial,none,none⟩ r

open RestrictedC (uleb32)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def code := Clang.Helpers.memory[2].program

/-- The general Clang parser and the specialized reader identify
exactly the same release declaration among arbitrary input trees. -/
theorem read_iff (t : Tree) :
    Clang.read t = some code ↔ UlebRead.read t = some uleb32 := by
  have found : Clang.read Header.importedUleb = some code :=
    Clang.Helpers.memory_read _ (List.getElem_mem (l := Clang.Helpers.memory) (n := 2) (by decide))
  constructor
  · intro ok
    rw [Clang.sound ok, ← Clang.sound found]
    exact Header.uleb_source
  · intro ok
    rw [UlebRead.sound ok, ← UlebRead.sound Header.uleb_source]
    exact found

theorem generated : Clang.read uleb32.tree = some code :=
  (read_iff _).mpr UlebRead.round_trip

theorem imported : Clang.read Header.importedUleb = some code := by
  rw [UlebRead.sound Header.uleb_source,generated]

def plan := (decode code).get (by rfl)

theorem decoded : decode code = some plan := (Option.some_get _).symm

theorem bounds :
    plan.initial = 0 ∧ plan.first = 0 ∧ plan.last = 28 ∧ plan.step = 7 ∧
      plan.eof = false ∧ plan.exhausted = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Give simp the imported instruction list without expanding the
other thirteen memory helpers. Check its identity in the kernel. -/
private def instructions : List RestrictedC.Verifier.Stmt := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr plan.body)

private theorem instructions_eq : plan.body = instructions := rfl

def insert (shift : UInt32) (b : UInt8) (acc : UInt32) :=
  acc ||| ((b.toUInt32 &&& 127) <<< shift)

/-- Until the terminating byte no store takes place. Overflow and
redundant final digits reject before the output assignment. -/
theorem step (shift : UInt32) (b : UInt8) (acc : UInt32) (valid : shift < 32) :
    sequence shift b ⟨acc,none,none⟩ plan.body =
    let next := insert shift b acc
    if shift = 28 ∧ b.toUInt32 > 15 then some ⟨acc,none,some false⟩
    else if b.toUInt32 < 128 then
      if shift ≠ 0 ∧ b.toUInt32 = 0 then some ⟨next,none,some false⟩
      else some ⟨next,some next,some true⟩
    else some ⟨next,none,none⟩ := by
  rw [instructions_eq]
  simp [instructions, sequence, execute, test, word, literal, result, insert, guard, valid]
  repeat' first | simp_all | split

end RegScript.CSource.UlebIR
