import RegScript.CSourceFrontend

/-! Import the same preprocessed translation unit for all compact
Zstd declarations. Disable libc fortification when rendering calls
so Clang prints the underlying memcpy and memset operations. -/
namespace RegScript.Zstd

private def unit := "../p2mr-program-compression/z16.c"
private def flags := #["-D_FORTIFY_SOURCE=0"]

elab "z16Function!" name:str : term => do
  let body ← CSource.clangDefinition name.getString (← Lean.getFileName) unit flags
  return Lean.mkStrLit body

elab "z16Enum!" name:str : term => do
  let value ← CSource.clangEnum name.getString (← Lean.getFileName) unit flags
  return Lean.mkNatLit value

end RegScript.Zstd
