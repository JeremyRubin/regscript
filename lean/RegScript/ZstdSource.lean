import RegScript.CSourceFrontend

/-! Import the same preprocessed translation unit for all compact
Zstd declarations. Disable libc fortification when rendering calls
so Clang prints the underlying memcpy and memset operations. -/
namespace RegScript.Zstd

private def unit := "../p2mr-program-compression/z16.c"
private def flags := #["-D_FORTIFY_SOURCE=0"]

/-- Upstream Clang prints always_inline before the signature. Apple
Clang also prints it after the parameters. Move only that exact
attribute, retaining it in the declaration checked by the kernel. -/
def clangZ16 (name file : String) : IO String := do
  let body ← CSource.clangDefinition name file unit flags
  let attr := "__attribute__((always_inline))"
  let some rest := body.dropPrefix? (attr ++ " ") | return body
  let first :: lines := rest.toString.splitOn "\n" | return body
  let some signature := first.dropSuffix? " {" | return body
  return String.intercalate "\n" ((signature.toString ++ " " ++ attr ++ " {") :: lines)

elab "z16Function!" name:str : term => do
  return Lean.mkStrLit (← clangZ16 name.getString (← Lean.getFileName))

elab "z16Enum!" name:str : term => do
  let value ← CSource.clangEnum name.getString (← Lean.getFileName) unit flags
  return Lean.mkNatLit value

end RegScript.Zstd
