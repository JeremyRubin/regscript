import RegScript.Verifier.Source.PackedWalk
import RegScript.ReleaseConstant

namespace RegScript.RestrictedC.Verifier.Walk

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Read the static initializer in the typed body checked by
`packed_constant_source`. Keep the full integer literals so a byte
outside the range 0 through 255 cannot match by truncation. -/
private def stringBytesOf (program : Program) : Option (List (List Nat)) := do
  let .block stmts := program.body | none
  let decl ← stmts.findSome? fun
    | .declare [v] => if v.name = "strings" ∧ v.isStatic then some v else none
    | _ => none
  let Expr.init _ rows ← decl.init | none
  rows.mapM fun row => do
    let .init _ bytes := row | none
    bytes.mapM fun byte => do
      let .convert .integral _ (.hex value _) := byte | none
      return value

theorem packed_constant_strings : stringBytesOf packedConstant =
    some (ReleaseMachine.specialStrings.map (List.map UInt8.toNat)) := by decide +kernel

end RegScript.RestrictedC.Verifier.Walk
