import Zstd.Paged.MatchPeriod
import Zstd.Paged.AdvanceState

/-! Each fragment installs its destination, checks the owner of
    its source and reports a completed page after copying. A failed
    source check leaves the just-installed destination in place. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def run (o : Output) (m : RAM) (pos dist len : Nat) : Nat × RAM × List Delivery :=
  if _live : 0 < len then
    if installedOwner o m pos dist = (pos-dist)/2048 then
      let n := ZstdMatch.pieceLength pos dist len
      let a := copied o m pos dist n
      let next := run o (o.after a pos n) (pos+n) dist (len-n)
      (next.1,next.2.1,deliveries o a pos n ++ next.2.2)
    else (0,o.install m pos,[])
  else (1,m,[])
termination_by len
decreasing_by
  have := ZstdMatch.piece_bounds (p := pos) (d := dist) _live
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
