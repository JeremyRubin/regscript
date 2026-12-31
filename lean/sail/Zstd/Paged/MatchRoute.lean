import VerifierFetch
import Zstd.Paged.MatchEnter
import Zstd.Paged.MatchFrameVerifier
import Zstd.Paged.MatchLookupVerifier
import Zstd.Paged.MatchMark
import Zstd.Paged.MatchRouteVerifier

/-! Compose the linked destination and source lookups. A source
    mismatch reaches the return block without touching last-use
    memory or reading the selected byte buffer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

def installedOwner (o : Output) (m : RAM) (pos dist : Nat) :=
  ownerValue o (o.install m pos) pos dist

def preparedRAM (o : Output) (m : RAM) (pos dist : Nat) :=
  o.note (o.install m pos) pos dist

theorem startMatch (hit : Link.AtPC text domain s fuel ZstdPC.copy w m)
    (h : Frame domain w) (layout : o.Layout domain) (ptr : w 10 = o.ptr)
    (bound : pos ≤ o.size) (read : readLE (saved w m) 4 (o.ptr+8) = pos) :
    Started text domain s ZstdPC.copy w m o pos :=
  frameCode.beginMatch verifier_image hit h layout ptr bound read

theorem finishMatch (frame : Frame domain w) (link : w 1 = address pc) (same : Fixed w t)
    (spills : Spills w m a) (status : t 19 ≤ 1)
    (hit : Link.AtPC text domain s fuel (ZstdPC.copy+207) t a) :
    ∃ u, Preserved w u ∧ u 10 = t 19 ∧ Link.AtPC text domain s (fuel+16) pc u a :=
  frameCode.exit verifier_image frame link same spills status hit

theorem route (hit : Link.AtPC text domain s fuel (ZstdPC.copy+40) t m)
    (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos)
    (live : pos < o.size) (prior : dist ≤ pos) (active : Active w t o dist len) :
    if installedOwner o m pos dist = (pos-dist)/2048 then
      ∃ k r, Prepared w r o pos dist len ∧
        Link.AtPC text domain s k (ZstdPC.copy+103) r (preparedRAM o m pos dist)
    else
      ∃ k r, Fixed w r ∧ r 19 = 0 ∧
        Link.AtPC text domain s k (ZstdPC.copy+207) r (o.install m pos) := by
  obtain ⟨_,_,first,cursor,current,offset,src⟩ :=
    routeCode.destination lookupCode verifier_image hit h st atPos live active
  have installed := st.install h pos
  obtain ⟨_,_,sel,check⟩ :=
    routeCode.selected lookupCode verifier_image src h installed live prior first cursor current offset
  obtain ⟨r,regs,status,go⟩ := routeCode.guardOwner verifier_image check h sel
  unfold installedOwner
  split
  · rename_i ok
    rw [if_pos ok.symm] at status go
    exact routeCode.mark verifier_image go h installed live regs status
  rename_i bad
  rw [if_neg (Ne.symm bad)] at status go
  exact ⟨_,r,regs.toFixed,status,go⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
