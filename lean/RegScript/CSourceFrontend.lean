import Lean

namespace RegScript.CSource

private def declarations (name file : String) (unit : String := "verify.c")
    (flags : Array String := #[]) : IO (List String) := do
  let here := System.FilePath.mk file
  let here ← if ← here.pathExists then pure here
    else Lean.findLean (← Lean.getSrcSearchPath) `RegScript.CSourceFrontend
  let source := here.parent.get! / ".." / ".." / "interpreter" / unit
  -- Lake also ships a Clang for extracted Lean C. Use the host toolchain's headers.
  let clang := (← IO.getEnv "REGSCRIPT_CLANG").getD "/usr/bin/clang"
  let p ← IO.Process.output {
    cmd := clang
    env := #[("DYLD_LIBRARY_PATH", none), ("DYLD_FALLBACK_LIBRARY_PATH", none)]
    args := flags ++ #["-std=c11", "-fsyntax-only",
    "-Xclang", "-ast-print", "-Xclang", "-ast-dump-filter", "-Xclang", name, source.toString]}
  unless p.exitCode == 0 do throw <| IO.userError s!"Clang failed to import {name}: {p.stderr}"
  return (("\n" ++ p.stdout).splitOn "\nPrinting ").filterMap fun entry =>
    (entry.dropPrefix? (name ++ ":\n")).map (·.trimAscii.toString)

/-- Look up an actual definition, ignoring forward declarations. A caller
may supply extra flags when importing a host-specific translation unit. -/
def clangDefinition (name file : String) (unit : String := "verify.c")
    (flags : Array String := #[]) : IO String := do
  let defs := (← declarations name file unit flags).filter (·.endsWith "}")
  match defs with
  | [body] => return body
  | _ => throw <| IO.userError s!"expected one definition of {name}, found {defs.length}"

/-- Quote one complete function or type definition printed by Clang for the
preprocessed production C translation unit. The consumer checks the whole
declaration against its supported grammar. Lake tracks changes to the C
inputs. Re-elaborate the importing module when selecting a different Clang. -/
elab "cFunction!" name:str : term => do
  return Lean.mkStrLit (← clangDefinition name.getString (← Lean.getFileName))

/-- Quote a definition from the translation unit implementing the physical reader. -/
elab "cMemoryFunction!" name:str : term => do
  return Lean.mkStrLit (← clangDefinition name.getString (← Lean.getFileName) "memory.c")

/-- Quote a definition from the experimental incremental LZ4 codec. -/
private def lz4Unit := "../studies/stark/lookback/lz4.c"

-- Give libc calls the same spelling across host Clang installations.
private def lz4Flags := #["-I", "../interpreter", "-D_FORTIFY_SOURCE=0"]

elab "cLZ4Function!" name:str : term => do
  return Lean.mkStrLit (← clangDefinition name.getString (← Lean.getFileName) lz4Unit lz4Flags)

/-- Quote the same complete declaration one line at a time. This keeps long
switches practical to compare in the kernel without allocating a single
concatenated string in the proof. -/
elab "cFunctionLines!" name:str : term => do
  let body ← clangDefinition name.getString (← Lean.getFileName)
  return Lean.toExpr (body.splitOn "\n")

/-- Import a base or policy opcode body in the translation unit that defines it. -/
elab "cHandlerLines!" unit:str name:str : term => do
  unless ["policy.c", "values.c", "hash.c"].contains unit.getString do
    throwError "expected a production opcode translation unit"
  let body ← clangDefinition name.getString (← Lean.getFileName) unit.getString
  return Lean.toExpr (body.splitOn "\n")

/-- Read the decimal initializer of an enumeration member from Clang. -/
def clangEnum (name file : String) (unit : String := "verify.c")
    (flags : Array String := #[]) : IO Nat := do
  let [decl] ← declarations name file unit flags
    | throw <| IO.userError s!"expected one definition of {name}"
  let some val := (decl.dropPrefix? (name ++ " = ")).bind (·.toString.toNat?)
    | throw <| IO.userError s!"expected a decimal enumeration value for {name}"
  return val

private def enumValue (name : String) (unit : String := "verify.c")
    (flags : Array String := #[]) : Lean.Elab.Term.TermElabM Lean.Expr := do
  return Lean.mkNatLit (← clangEnum name (← Lean.getFileName) unit flags)

/-- Import an explicit nonnegative decimal enumeration constant. Other
initializer expressions require their own translation. -/
elab "cEnumValue!" name:str : term => enumValue name.getString

elab "cLZ4EnumValue!" name:str : term => enumValue name.getString lz4Unit lz4Flags

end RegScript.CSource
