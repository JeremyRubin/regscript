import RegScript.NativeScanGrammar
import RegScript.ReleaseRangeWalk
import RegScript.ReleaseScan

namespace RegScript.CSource.ReleaseScan
open Native Wire
open ReleaseControl (FrameReader FrameGrammar)

variable (decode : FrameReader) [FrameGrammar decode]

def grammar (d : ReleaseControl.Directory) (definition : Option Nat) : Scan.Grammar where
  read := ReleaseRange.physical decode d definition
  part := ReleaseRange.scanPart decode d definition
  empty := ReleaseRange.scanPart_nil decode d definition
  parts := ReleaseRange.partition decode d definition
  next := ReleaseRange.scanPart_cons decode d definition

theorem root_part (d : ReleaseControl.Directory) (definition : Option Nat) (wire : Bytes) :
    ((grammar decode d definition).part 0 0 wire) =
      ReleaseRange.status (ReleaseControl.scan d definition wire decode).status := by
  change ReleaseRange.scanFuel decode d definition wire.length 0 0 wire = _
  rw [ReleaseRange.scanFuel_eq, ReleaseControl.scanBytes_eq d definition wire.length ⟨0,0⟩ 0 wire [] decode]
  rfl

end RegScript.CSource.ReleaseScan
