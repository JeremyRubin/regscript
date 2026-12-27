import InputLoopCode
import InputItem

/-! The high half chooses three or five bytes. A second comparison
  overrides either candidate with one byte for lengths below 253.
  The pointer check is reached only when the loaded length is nonzero. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w t caller : Registers} {base start fuel addr n physical left : Nat}

variable {ptr : Nat}

private theorem overwrite (w : Registers) (x y : Nat) :
    put (put w 31 x) 31 y = put w 31 y := by
  funext i
  by_cases eq : i = 31 <;> simp [put, eq]

private theorem candidate (code : LoopCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+72) w m) (size : w 30 = n) :
    ∃ k, Link.AtPC text domain s k (start+77) (put w 31 (if n ≤ 65535 then 3 else 5)) m := by
  have branch := code.high rv w
  dsimp only at branch
  have test : put w 31 (rv.right (w 30) 16) 31 = n / 65536 := by
    change (w 30 >>> 16) = _
    rw [size, Nat.shiftRight_eq_div_pow]
  rw [test] at branch
  by_cases short : n ≤ 65535
  · rw [if_pos (by omega)] at branch
    have next := hit.then_tail image (by decide) branch
    have done := next.then_tail image (by decide) (code.setThree rv _)
    rw [overwrite] at done
    rw [if_pos short]
    exact ⟨_, done⟩
  rw [if_neg (by omega)] at branch
  have next := hit.then_tail image (by decide) branch
  have done := next.then_tail image (by decide) (code.five rv _)
  rw [overwrite] at done
  rw [if_neg short]
  exact ⟨_, done⟩

private theorem compact (code : LoopCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+72) w m)
    (size : w 30 = n) (threshold : w 6 = 253) :
    ∃ k, Link.AtPC text domain s k (start+79)
      (put w 31 (if n < 253 then 1 else if n ≤ 65535 then 3 else 5)) m := by
  let v := put w 31 (if n ≤ 65535 then 3 else 5)
  obtain ⟨_, next⟩ := candidate code image hit size
  have step := code.low rv v
  rw [show v 30 = n from size, show v 6 = 253 from threshold] at step
  by_cases short : n < 253
  · rw [if_neg (Nat.not_le.mpr short)] at step
    have one := (next.then_tail image (by decide) step).then_tail image (by decide) (code.one rv v)
    unfold v at one
    rw [overwrite] at one
    rw [if_pos short]
    exact ⟨_, one⟩
  rw [if_pos (Nat.le_of_not_gt short)] at step
  rw [if_neg short]
  exact ⟨_, next.then_tail image (by decide) step⟩

theorem LoopCode.measure (code : LoopCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+67) w m)
    (cursor : w 5 = addr+8) (threshold : w 6 = 253) (cap : w 14 = 4000000)
    (item : WitnessItem domain m addr ptr n) (bound : n ≤ 4000000) :
    ∃ k, Link.AtPC text domain s k (start+79)
      (put (put w 30 n) 31 (if n < 253 then 1 else if n ≤ 65535 then 3 else 5)) m := by
  have := item.room
  let t := put w 30 n
  have next : Link.AtPC text domain s (fuel+2) (start+69) t m := by
    apply hit.then_segment image (by decide)
    rw [code.length, cursor, cap, show rv.plus (addr+8) 0 = addr+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => item.mapped i (by omega) (by omega)) item.length ?_
    dsimp only
    rw [if_neg (Nat.not_lt.mpr bound)]
    exact Link.Reaches.tail _ _ _ _
  have branch := code.empty rv t
  rw [show t 30 = n from rfl] at branch
  by_cases zero : n = 0
  · rw [if_pos zero] at branch
    exact compact code image (next.then_tail image (by decide) branch) rfl threshold
  rw [if_neg zero] at branch
  have load := next.then_tail image (by decide) branch
  have valid : Link.AtPC text domain s (fuel+2+1+2) (start+72) (put t 31 ptr) m := by
    apply load.then_segment image (by decide)
    rw [code.data, show t 5 = addr+8 from cursor,
      show rv.plus (addr+8) (2^64-8) = addr by simp only [rv, add]; omega]
    refine Link.Reaches.load (fun i lo hi => item.mapped i lo (by omega)) item.data ?_
    dsimp only
    rw [if_neg (item.live zero)]
    exact Link.Reaches.tail _ _ _ _
  have done := compact code image valid (n := n) rfl threshold
  rw [overwrite] at done
  exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
