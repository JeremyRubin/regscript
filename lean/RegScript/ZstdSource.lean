import RegScript.CSourceFrontend

namespace RegScript.Zstd
open Lean (Json)

def decoderUnit := "../p2mr-program-compression/z16.c"
def decoderFlags := #["-D_FORTIFY_SOURCE=0"]

elab "z16Enum!" name:str : term => do
  let value ← CSource.clangEnum name.getString (← Lean.getFileName) decoderUnit decoderFlags
  return Lean.mkNatLit value

-- LL, OF and ML have no tag or typedef. A name filter would lose the
-- enclosing declaration and the order that determines their values.
private def interface (roots : Array Json) : Except String (List String × String) := do
  let #[root] := roots | throw "expected a single translation unit"
  let decls ← (← root.getObjVal? "inner").getArr?
  let named (j : Json) (s : String) := j.getObjValD "name" == .str s
  let kind (j : Json) (s : String) := j.getObjValD "kind" == .str s
  let #[alphabet] := decls.filter (fun j => kind j "EnumDecl" &&
      ((j.getObjValD "inner").getArr?.toOption.getD #[]).any (named · "LL"))
    | throw "expected one sequence alphabet"
  let keys ← (← (← alphabet.getObjVal? "inner").getArr?).toList.mapM fun member => do
    unless kind member "EnumConstantDecl" && member.getObjValD "inner" == .null &&
        (← CSource.clangType (← member.getObjVal? "type")) == "int" do
      throw "unsupported sequence alphabet"
    member.getObjValAs? String "name"
  let #[page] := decls.filter (fun j => kind j "TypedefDecl" && named j "Z16Page")
    | throw "expected one Z16Page typedef"
  let #[ptr] ← (← page.getObjVal? "inner").getArr? | throw "unsupported Z16Page typedef"
  let ty ← CSource.clangType (← page.getObjVal? "type")
  unless kind ptr "PointerType" && (← CSource.clangType (← ptr.getObjVal? "type")) == ty do
    throw "unsupported Z16Page pointer"
  return (keys,ty)

elab "z16Interface!" : term => do
  let roots ← CSource.clangDeclarations "" (← Lean.getFileName) decoderUnit decoderFlags
  match interface roots with
  | .ok sig => return Lean.toExpr sig
  | .error msg => throwError "{msg}"

/-- Upstream Clang prints always_inline before the signature. Apple
Clang also prints it after the parameters. Move only that exact
attribute, retaining it in the declaration checked by the kernel. -/
def clangZ16 (name file : String) : IO String := do
  let body ← CSource.clangDefinition name file decoderUnit decoderFlags
  let attr := "__attribute__((always_inline))"
  let some rest := body.dropPrefix? (attr ++ " ") | return body
  let first :: lines := rest.toString.splitOn "\n" | return body
  let some signature := first.dropSuffix? " {" | return body
  return String.intercalate "\n" ((signature.toString ++ " " ++ attr ++ " {") :: lines)

end RegScript.Zstd
