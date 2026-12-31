import Zstd.Paged.MatchCopy
import Zstd.Paged.Advance
import Zstd.Paged.AdvanceVerifier

/-! A completed fragment may call the page visitor or fall through
    to the same countdown. The back edge preserves the match distance. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier ZstdMatch

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {n : Nat}

private theorem countdown (go : Resume domain s (ZstdPC.copy+38) v m)
    (active : Active w t o dist len) (count : t 8 = n) (yes : t 19 = 1)
    (same : Restores t v) (bound : len < 2^31) (le : n ≤ len) :
    ∃ k r, Active w r o dist (len-n) ∧ r 19 = 1 ∧
      Link.AtPC text domain s k (if len-n = 0 then ZstdPC.copy+207 else ZstdPC.copy+40) r m := by
  have path := routeCode.more rv v
  dsimp only at path
  rw [same 26 (by decide) rfl,same 8 (by decide) rfl,
    active.remaining,count,subWordSmall bound le] at path
  have next : Active w (put v 26 (len-n)) o dist (len-n) := by
    refine ⟨⟨(same 2 (by decide) rfl).trans active.stack,?_⟩,
      (same 9 (by decide) rfl).trans active.distance,
      (same 18 (by decide) rfl).trans active.output,
      (same 23 (by decide) rfl).trans active.threshold,
      (same 24 (by decide) rfl).trans active.short,rfl,
      (same 27 (by decide) rfl).trans active.page⟩
    intro j q ne free
    refine Eq.trans ?_ (active.other j q ne free)
    simp [slots] at free
    rw [put,if_neg (by omega),same j (by omega) q]
  rw [show put v 26 (len-n) 26 = len-n from rfl] at path
  suffices h : ∃ k, Link.AtPC text domain s k (if len-n = 0 then ZstdPC.copy+207 else ZstdPC.copy+40)
      (put v 26 (len-n)) m from
    ⟨h.choose,_,next,(same 19 (by decide) rfl).trans yes,h.choose_spec⟩
  split
  · rename_i stop
    rw [if_pos stop] at path
    exact go.then_tail (by decide) path
  rename_i more
  rw [if_neg more] at path
  exact go.then_tail (by decide) path

def StepResult (domain : Nat → Prop) (w : Registers) (o : Output) (m : RAM)
    (pos dist len n : Nat) (s : Cpu) (events : List Delivery) :=
  let a := copied o m pos dist n
  events = deliveries o a pos n ∧ ∃ k r, Active w r o dist (len-n) ∧ r 19 = 1 ∧
    Link.AtPC text domain s k (if len-n = 0 then ZstdPC.copy+207 else ZstdPC.copy+40) r (o.after a pos n)

theorem step (hit : Link.AtPC text domain s fuel (ZstdPC.copy+103) t (preparedRAM o m pos dist))
    (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos)
    (prep : Prepared w t o pos dist len)
    (ok : installedOwner o m pos dist = (pos-dist)/2048)
    (prior : dist ≤ pos) (positive : 0 < dist) (window : dist ≤ 16384)
    (length : 0 < len) (size : pos+len ≤ o.size)
    (frag : Fragment domain o (copied o m pos dist (pieceLength pos dist len))
      pos (pieceLength pos dist len)) :
    ThroughPages domain o.visit o.arg
      (StepResult domain w o m pos dist len (pieceLength pos dist len)) s := by
  have := h.limit
  have le := (piece_bounds (p := pos) (d := dist) length).2.1
  apply ThroughPages.memory (copyFragment hit h st atPos prep ok prior positive window length size)
  rintro back ⟨r,active,count,yes,go⟩
  apply (zstd_match_advance.step go frag active.output count (by decide)).map
  rintro next events ⟨eq,v,same,hit⟩
  exact ⟨eq,countdown hit active count yes same (by omega) le⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
