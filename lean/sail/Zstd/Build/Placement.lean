import Zstd.Build.State

/-! The same ordered writes on the wire symbols and in linked RAM. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def edits (log : Nat) (freq : List Int) :=
  (ZstdFse.spread log (positive freq).length).zip (positive freq)

def place (w : Registers) (writes : List (Nat × Nat)) (m : RAM) :=
  writes.foldl (fun a p => storeLE a 1 (sym w p.1) p.2) m

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
