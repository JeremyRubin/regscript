import RegScript.NativeScanGrammar
import RegScript.ReleaseRangeWalk
import RegScript.ReleaseScan

namespace RegScript.CSource.ReleaseScan
open Native Wire

def grammar (d : ReleaseControl.Directory) (definition : Option Nat) : Scan.Grammar where
  read := ReleaseRange.physical d definition
  part := ReleaseRange.scanPart d definition
  empty := ReleaseRange.scanPart_nil d definition
  parts := ReleaseRange.partition d definition
  next := ReleaseRange.scanPart_cons d definition

theorem root_part (d : ReleaseControl.Directory) (definition : Option Nat) (wire : Bytes) :
    ((grammar d definition).part 0 0 wire) =
      ReleaseRange.status (ReleaseControl.scan d definition wire).status := by
  change ReleaseRange.scanFuel d definition wire.length 0 0 wire = _
  rw [ReleaseRange.scanFuel_eq, ReleaseControl.scanBytes_eq d definition wire.length ⟨0,0⟩ 0 wire []]
  rfl

end RegScript.CSource.ReleaseScan
