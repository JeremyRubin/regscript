import Zstd.Paged.MatchStep

/-! Each iteration consumes a nonempty fragment ending no later than
    either page boundary. A source-owner mismatch exits immediately. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier ZstdMatch

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}


def LoopResult (domain : Nat → Prop) (w : Registers) (result : Nat × RAM × List Delivery)
    (s : Cpu) (events : List Delivery) :=
  events = result.2.2 ∧ ∃ k r, Fixed w r ∧ r 19 = result.1 ∧
    Link.AtPC text domain s k (ZstdPC.copy+207) r result.2.1

theorem loop (hit : Link.AtPC text domain s fuel (ZstdPC.copy+40) t m)
    (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos)
    (visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc)
    (active : Active w t o dist len)
    (prior : dist ≤ pos) (positive : 0 < dist) (window : dist ≤ 16384)
    (length : 0 < len) (size : pos+len ≤ o.size) :
    ThroughPages domain o.visit o.arg (LoopResult domain w (run o m pos dist len)) s := by
  induction len using Nat.strongRecOn generalizing s fuel t m pos with
  | ind len ih =>
  have path := route hit h st atPos (by omega) prior active
  rw [run,dif_pos length]
  by_cases ok : installedOwner o m pos dist = (pos-dist)/2048
  case neg =>
    rw [if_neg ok] at path ⊢
    obtain ⟨k,r,fixed,no,exit⟩ := path
    exact .done ⟨rfl,k,r,fixed,no,exit⟩
  rw [if_pos ok] at path ⊢
  dsimp only
  obtain ⟨k,r,prep,start⟩ := path
  obtain ⟨live,le,room,_⟩ := piece_bounds (p := pos) (d := dist) length
  have frag := copied.fragment h st atPos visit live (by omega) room dist
  apply (step start h st atPos prep ok prior positive window length size frag).bind
  rintro back events ⟨rfl,next,u,regs,yes,go⟩
  by_cases stop : len-pieceLength pos dist len = 0
  · rw [if_pos stop] at go
    rw [stop,run,dif_neg (by omega)]
    exact .done ⟨rfl,next,u,regs.toFixed,yes,go⟩
  rw [if_neg stop] at go
  obtain ⟨st',atPos'⟩ := copied.after frag atPos
  apply (ih _ (by omega) go st' atPos' regs (by omega) (by omega) (by omega)).map
  rintro final tail ⟨rfl,post⟩
  exact ⟨rfl,post⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
