import InputLoopStep

/-! The pooled call has exactly three or four items. Starting after
  sizing the program, charge the control and the optional annex once
  each and hand the untouched argument registers to the leaf tests. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w t caller : Registers} {base start fuel addr n physical left : Nat}

variable {ptr p k : Nat}

theorem LoopCode.three (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+63) w m)
    (fixed : Fixed base caller w) (top : w 7 = 0x3d1000) (cap : w 14 = 4000000)
    (count : w 13 = 3) (item : WitnessItem domain m (w 12+32) ptr n)
    (enough : w 29 + itemSize n ≤ 4000000) :
    ∃ fuel t, Link.AtPC text domain s fuel (start+85) t m ∧ Fixed base caller t ∧
      (∀ i ∈ [10,11,12,13,15,16,28], t i = w i) ∧ t 29 = w 29 + itemSize n := by
  obtain ⟨_, first, state⟩ := code.enter image hit fixed top cap (left := 1) count (by decide)
  obtain ⟨_, _, next, done⟩ := code.turn image first state item enough (by decide)
  exact ⟨_, _, next, done.toFixed, done.args, done.subtotal⟩

theorem LoopCode.four (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+63) w m)
    (fixed : Fixed base caller w) (top : w 7 = 0x3d1000) (cap : w 14 = 4000000)
    (count : w 13 = 4) (item : WitnessItem domain m (w 12+32) ptr n)
    (annex : WitnessItem domain m (w 12+48) p k)
    (enough : w 29 + itemSize n + itemSize k ≤ 4000000) :
    ∃ fuel t, Link.AtPC text domain s fuel (start+85) t m ∧ Fixed base caller t ∧
      (∀ i ∈ [10,11,12,13,15,16,28], t i = w i) ∧ t 29 = w 29 + itemSize n + itemSize k := by
  obtain ⟨_, first, state⟩ := code.enter image hit fixed top cap (left := 2) count (by decide)
  obtain ⟨_, _, again, current⟩ := code.turn image first state item (by omega) (by decide)
  obtain ⟨_, _, next, done⟩ := code.turn image again current annex enough (by decide)
  exact ⟨_, _, next, done.toFixed, done.args, done.subtotal⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
