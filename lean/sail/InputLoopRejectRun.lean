import InputLoopReject
import InputLoopLinked

/-! The linked rejection branch reaches the same saved frame for a
  bad control in either witness form or a bad fourth item after a
  successfully charged control. No witness or stack bytes change. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w t caller : Registers} {base start fuel addr n physical left : Nat}

variable {ptr k : Nat}

theorem LoopCode.rejectControl (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+63) w m)
    (fixed : Fixed base caller w) (top : w 7 = 0x3d1000) (cap : w 14 = 4000000)
    (count : w 13 = 3 ∨ w 13 = 4) (small : w 29 ≤ 4000000)
    (bad : BadItem domain m (w 12+32) (w 29) n) :
    ∃ fuel t, Link.AtPC text domain s fuel (start+193) t m ∧ Fixed base caller t := by
  obtain ⟨_, first, state⟩ := code.enter image hit fixed top cap
    (left := w 13-2) (by omega) (by omega)
  exact code.rejectItem image first state small bad

theorem LoopCode.rejectAnnex (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+63) w m)
    (fixed : Fixed base caller w) (top : w 7 = 0x3d1000) (cap : w 14 = 4000000)
    (count : w 13 = 4) (item : WitnessItem domain m (w 12+32) ptr n)
    (enough : w 29 + itemSize n ≤ 4000000)
    (bad : BadItem domain m (w 12+48) (w 29 + itemSize n) k) :
    ∃ fuel t, Link.AtPC text domain s fuel (start+193) t m ∧ Fixed base caller t := by
  obtain ⟨_, first, state⟩ := code.enter image hit fixed top cap (left := 2) count (by decide)
  obtain ⟨_, _, again, current⟩ := code.turn image first state item enough (by decide)
  exact code.rejectItem image again current enough bad

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
