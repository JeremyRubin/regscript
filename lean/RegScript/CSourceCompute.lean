import RegScript.Compute
import RegScript.CSourceFrontend
import Lean

/-! Translate the four straight-line C pricing helpers from Clang's printed
definitions. Expressions use natural arithmetic; callers validate the small
nonnegative argument bounds before calling them. The comparison is against
the release tariff, independently stated in RegScript.Compute. -/
namespace RegScript.CSource.Compute

open Lean Elab Term

private def importReturn (name file : String) : IO String := do
  let body ← RegScript.CSource.clangDefinition name file "hash.c"
  let lines := (body.splitOn "\n").map (·.trimAscii.toString)
  let (signature, expression, locals) ← match lines with
    | [sig, ret, "}"] => pure (sig, ret, "")
    | [sig, "size_t revisits = rounds ? rounds - 1 : 0;", ret, "}"] =>
      pure (sig, ret, "let revisits := if rounds = 0 then 0 else rounds - 1; ")
    | _ => throw <| IO.userError s!"unexpected C pricing body: {body}"
  let expected := match name with
    | "units" => "static inline size_t units(size_t n, size_t width) {"
    | "blocks" => "static size_t blocks(size_t len) {"
    | "declared_chain_work" => "static size_t declared_chain_work(size_t prefix, size_t parts, unsigned int width, unsigned int size, unsigned int rounds) {"
    | "declared_path_work" => "static size_t declared_path_work(size_t preimage, unsigned int depth, unsigned int leaf) {"
    | _ => ""
  unless signature == expected do throw <| IO.userError s!"unexpected C helper signature: {signature}"
  let some stmt := expression.dropPrefix? "return " | throw <| IO.userError "expected return"
  let some expr := stmt.dropSuffix? ";" | throw <| IO.userError "unterminated return"
  let text := (expr.toString.replace "units(" "units (").replace "blocks(" "blocks ("
  return locals ++ text.replace "prefix" "pre"

elab "hashReturn!" name:str : term => do
  let src ← importReturn name.getString (← getFileName)
  match Parser.runParserCategory (← getEnv) `term src with
  | .error e => throwError "unsupported pricing expression {src}: {e}"
  | .ok stx => elabTerm stx (some (mkConst ``Nat))

private def units (args : Nat × Nat) : Nat :=
  let (n, width) := args
  hashReturn! "units"

private def blocks (len : Nat) : Nat := hashReturn! "blocks"
def chain (pre parts width size rounds : Nat) : Nat := hashReturn! "declared_chain_work"
def path (preimage depth leaf : Nat) : Nat := hashReturn! "declared_path_work"

private theorem eight (n : Nat) : units (n, 8) = (n + 7) / 8 := by simp [units]
private theorem padded (n : Nat) : blocks n = RegScript.Compute.blocks n := by
  simp [blocks, units, RegScript.Compute.blocks]

theorem chain_eq (pre parts width size rounds : Nat) :
    chain pre parts width size rounds = RegScript.Compute.chain pre parts width size rounds := by
  cases rounds <;> simp [chain, RegScript.Compute.chain, eight, padded]

theorem path_eq (preimage depth leaf : Nat) :
    path preimage depth leaf = RegScript.Compute.path preimage depth leaf := by
  simp [path, RegScript.Compute.path, eight, padded]

end RegScript.CSource.Compute
