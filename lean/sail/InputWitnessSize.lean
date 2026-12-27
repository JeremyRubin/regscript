import InputWitnessCode

/-! The size prefix of the transmitted program uses one, three or
  five bytes. Only the low-length branch overwrites the first choice. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base start pc fuel wire bytes len ptr n : Nat}

def wide (w : Registers) (n : Nat) :=
  put (put w 14 (rv.right (w 5) 16)) 29 (if n ≤ 65535 then 3 else 5)

def sized (w : Registers) (n : Nat) :=
  put (put w 14 253) 29 (if n < 253 then 1 else if n ≤ 65535 then 3 else 5)

theorem CountCode.wide (code : CountCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+47) w m)
    (size : w 5 = n) :
    ∃ k, Link.AtPC text domain s k (start+52) (wide w n) m := by
  have branch := code.high rv w
  dsimp only at branch
  have test : put w 14 (rv.right (w 5) 16) 14 = n / 65536 := by
    change (w 5 >>> 16) = _
    rw [size, Nat.shiftRight_eq_div_pow]
  rw [test] at branch
  unfold Input.wide
  by_cases small : n ≤ 65535
  · rw [if_pos (by omega)] at branch
    rw [if_pos small]
    exact ⟨_, (hit.then_tail image (by decide) branch).then_tail image (by decide)
      (code.three rv _)⟩
  rw [if_neg (by omega)] at branch
  rw [if_neg small]
  exact ⟨_, (hit.then_tail image (by decide) branch).then_tail image (by decide)
    (code.five rv _)⟩

private theorem finishWide (w : Registers) (n : Nat) :
    put (wide w n) 14 (rv.plus 0 253) = put (put w 14 253) 29 (if n ≤ 65535 then 3 else 5) := by
  have value : rv.plus 0 253 = 253 := rfl
  rw [value]
  funext i
  by_cases a : i = 14 <;> by_cases b : i = 29 <;> simp [wide, put, a, b]

theorem CountCode.size (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+47) w m) (size : w 5 = n) :
    ∃ k, Link.AtPC text domain s k (start+55) (sized w n) m := by
  obtain ⟨_, next⟩ := code.wide image hit size
  have branch := code.tiny rv (Input.wide w n)
  dsimp only at branch
  rw [show Input.wide w n 5 = n from size,
    show put (Input.wide w n) 14 (rv.plus 0 253) 14 = 253 from rfl] at branch
  unfold sized
  by_cases small : n < 253
  · rw [if_neg (by omega)] at branch
    have mid := next.then_tail image (by decide) branch
    have last := mid.then_tail image (by decide) (code.one rv _)
    rw [if_pos small]
    have eq : put (put (Input.wide w n) 14 (rv.plus 0 253)) 29 (rv.plus 0 1) =
        put (put w 14 253) 29 1 := by
      rw [finishWide, show rv.plus 0 1 = 1 from rfl]
      funext i
      by_cases a : i = 29 <;> simp [put, a]
    rw [eq] at last
    exact ⟨_, last⟩
  rw [if_pos (by omega), finishWide] at branch
  rw [if_neg small]
  exact ⟨_, next.then_tail image (by decide) branch⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
