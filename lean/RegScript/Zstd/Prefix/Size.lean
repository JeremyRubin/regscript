import RegScript.Zstd.Prefix.Read
import RegScript.Zstd.Parser

namespace RegScript.Zstd.Prefix
open RestrictedC.Verifier (Expr Stmt Program)

namespace Size

/-- The returned boolean and any store to *decoded_size are separate
observations. A second store or a store through null fails execution. -/
abbrev Reply := Option (Bool × Option Nat)

private structure Locals where
  input : Option Pointer := none
  tapeDeclared : Bool := false
  size : Option Nat := none
  written : Option Nat := none

private def scalar (s : Locals) (x : Expr) :=
  word {input := none, size := s.size} x

private def test (dest : Bool) (s : Locals) : Expr → Option Bool
  | .unary "!" "int" (.load (.param "decoded_size" "size_t *")) => some (!dest)
  | .unary "!" "int" x => return (← scalar s x) = 0
  | .op "||" "int" x y => do
    if ← test dest s x then return true
    test dest s y
  | _ => none

section
variable (reader : Program) (body : Pointer) (dest : Bool)

mutual
  private def execute (s : Locals) (next : Locals → Reply) : Stmt → Reply
    | .absent => next s
    | .block xs => sequence s next xs
    | .declare [⟨"in","Input",some (.init "Input"
        [.load (.param "body" "const uint8_t *"),.load (.param "body_size" "size_t")]),none,false⟩] =>
      next {s with input := some body}
    | .declare [⟨"tape","const uint8_t *",none,none,false⟩] =>
      next {s with tapeDeclared := true}
    | .declare [⟨"size","unsigned int",some (.call "unsigned int"
        (.convert .function "unsigned int (*)(Input *, const uint8_t **)"
          (.fn "read_prefix" "unsigned int (Input *, const uint8_t **)"))
        [.unary "&" "Input *" (.var "in" "Input"),
         .unary "&" "const uint8_t **" (.var "tape" "const uint8_t *")]),none,false⟩] => do
      guard s.tapeDeclared
      let parsed ← Prefix.run (← s.input) reader
      next {s with size := some ((parsed.map Parsed.size).getD 0)}
    | .branch c y n => do
      if ← test dest s c then execute s next y else execute s next n
    | .eval (.op "=" "size_t" (.unary "*" "size_t"
        (.load (.param "decoded_size" "size_t *"))) x) => do
      guard s.written.isNone
      guard dest
      next {s with written := some (← scalar s x)}
    | .ret (.convert .truth "_Bool" x) => return ((← scalar s x) != 0,s.written)
    | _ => none

  private def sequence (s : Locals) (next : Locals → Reply) : List Stmt → Reply
    | [] => next s
    | x :: xs => execute s (fun t => sequence t next xs) x
end

def run : Program → Reply
  | ⟨"z16_size","_Bool","",
      [⟨"body","const uint8_t *",none,none,false⟩,⟨"body_size","size_t",none,none,false⟩,
       ⟨"decoded_size","size_t *",none,none,false⟩],stmt⟩ =>
    execute reader body dest {} (fun _ => none) stmt
  | _ => none
end

def imported :=
  (Recovery.imports.find? (fun x => x.program.name == "z16_size")).get (by rfl)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem call (reader : Program) (input : Pointer) (dest : Bool) :
    run reader input dest imported.program = (do
      let parsed ← Prefix.run input reader
      let size := (parsed.map Parsed.size).getD 0
      if ← (do if decide (size = 0) then return true else return !dest) then
        return (false,none)
      guard dest
      return (true,some size)) := by
  rfl

/-- Both outcomes execute. A rejected call leaves the destination alone. -/
theorem run_eq (input : Pointer) (dest : Bool) :
    run Prefix.imported.program input dest imported.program =
      some ((Native.sizeABI input dest).isSome,Native.sizeABI input dest) := by
  rw [call,Prefix.run_eq]
  unfold Native.sizeABI
  cases input.bind Native.readPrefix with
  | none => rfl
  | some h =>
    by_cases zero : h.size = 0 <;> cases dest <;>
      simp [report,RestrictedC.sizeQuery,RestrictedC.SizeCheck.accept,guard,zero] <;> rfl

end Size

open CSource.Clang (readDeclaration)
open RestrictedC (prefixProgram sizeQuery)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Whether size_t is the decoder's unsigned int in this translation unit. -/
def narrow : Bool :=
  match Recovery.layout.val with
  | .uint => true
  | _ => false

private theorem parsed :
    readDeclaration (prefixProgram.tree narrow) = some (false,imported.program) := by
  have mem : imported ∈ Recovery.imports := List.get_find?_mem _
  exact Recovery.read_imports _ (List.mem_append_left _ mem)

/-- Run the parser result against the same body and output convention. -/
theorem read_prefix (input : Pointer) :
    (do
      let (false,p) ← readDeclaration (prefixProgram.tree narrow) | none
      run input p) = some ((input.bind Native.readPrefix).map report) := by
  rw [parsed]
  exact run_eq input

/-- Parse and execute both declarations with the decoder's recovered
size_t layout. The size query leaves witness admission to the caller. -/
theorem z16_size (input : Pointer) (dest : Bool) :
    (do
      let (false,p) ← readDeclaration (prefixProgram.tree narrow) | none
      let (false,q) ← readDeclaration (sizeQuery.tree narrow) | none
      Size.run p input dest q) =
      some ((Native.sizeABI input dest).isSome,Native.sizeABI input dest) := by
  have mem : Size.imported ∈ Recovery.imports := List.get_find?_mem _
  have size : readDeclaration (sizeQuery.tree narrow) = some (false,Size.imported.program) :=
    Recovery.read_imports _ (List.mem_append_left _ mem)
  rw [parsed,size]
  exact Size.run_eq input dest

open Lean in
run_cmd do
  for name in [``Little.parsed,``Little.le16,``Little.le32,``run_eq,``Size.run_eq,
      ``read_prefix,``z16_size] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in prefix proof {name}"

end RegScript.Zstd.Prefix
