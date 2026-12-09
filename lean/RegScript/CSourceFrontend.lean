import Lean

namespace RegScript.CSource

private def declarations (name file : String) : IO (List String) := do
  let here := System.FilePath.mk file
  let here ← if ← here.pathExists then pure here
    else Lean.findLean (← Lean.getSrcSearchPath) `RegScript.CSourceFrontend
  let source := here.parent.get! / ".." / ".." / "interpreter" / "verify.c"
  -- Lake also ships a Clang for extracted Lean C. Use the host toolchain's headers.
  let clang := (← IO.getEnv "REGSCRIPT_CLANG").getD "/usr/bin/clang"
  let p ← IO.Process.output {
    cmd := clang
    env := #[("DYLD_LIBRARY_PATH", none), ("DYLD_FALLBACK_LIBRARY_PATH", none)]
    args := #["-std=c11", "-fsyntax-only",
    "-Xclang", "-ast-print", "-Xclang", "-ast-dump-filter", "-Xclang", name, source.toString]}
  unless p.exitCode == 0 do throw <| IO.userError s!"Clang failed to import {name}: {p.stderr}"
  return (("\n" ++ p.stdout).splitOn "\nPrinting ").filterMap fun entry =>
    (entry.dropPrefix? (name ++ ":\n")).map (·.trimAscii.toString)

private def definition (name file : String) : IO String := do
  let defs := (← declarations name file).filter (·.endsWith "}")
  match defs with
  | [body] => return body
  | _ => throw <| IO.userError s!"expected one definition of {name}, found {defs.length}"

/-- Quote one complete function or type definition printed by Clang for the
preprocessed production C translation unit. The consumer checks the whole
declaration against its supported grammar. Re-elaborate the importing module
after changing C sources, headers, the frontend or its compilation flags. -/
elab "cFunction!" name:str : term => do
  return Lean.mkStrLit (← definition name.getString (← Lean.getFileName))

/-- Quote the same complete declaration one line at a time. This keeps long
switches practical to compare in the kernel without allocating a single
concatenated string in the proof. -/
elab "cFunctionLines!" name:str : term => do
  let body ← definition name.getString (← Lean.getFileName)
  return Lean.toExpr (body.splitOn "\n")

/-- Import an explicit nonnegative decimal enumeration constant. Other
initializer expressions require their own translation. -/
elab "cEnumValue!" name:str : term => do
  let name := name.getString
  let [decl] ← declarations name (← Lean.getFileName) | throwError "expected one definition of {name}"
  let some val := (decl.dropPrefix? (name ++ " = ")).bind (·.toString.toNat?)
    | throwError "expected a decimal enumeration value for {name}"
  return Lean.mkNatLit val

end RegScript.CSource
