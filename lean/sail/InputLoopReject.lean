import InputLoopStep

/-! Verification stops at the first bad descriptor. An oversized
  length fails before reading the data pointer. A zero-length item
  can still push the physical total over the cap through its prefix. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w t caller : Registers} {base start fuel addr n physical left : Nat}

structure BadItem (domain : Nat → Prop) (m : RAM) (slot subtotal n : Nat) : Prop where
  mapped : Mapped domain 16 slot
  room : slot+16 ≤ 2^64
  length : readLE m 8 (slot+8) = n
  bad : 4000000 < n ∨ (n ≠ 0 ∧ readLE m 8 slot = 0) ∨ 4000000 < subtotal + itemSize n

private theorem lengthTest (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+67) w m)
    (h : LoopState base caller v w addr left physical) (bad : BadItem domain m addr physical n) :
    Link.AtPC text domain s (fuel+2) (if 4000000 < n then start+193 else start+69)
      (put w 30 n) m := by
  have := bad.room
  apply hit.then_segment image (by decide)
  rw [code.length, h.cursor bad.room, h.cap,
    show rv.plus (addr+8) 0 = addr+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => bad.mapped i (by omega) (by omega)) bad.length ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem nullData (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+69) (put w 30 n) m)
    (h : LoopState base caller v w addr left physical) (bad : BadItem domain m addr physical n)
    (nonempty : n ≠ 0) (null : readLE m 8 addr = 0) :
    Link.AtPC text domain s (fuel+1+2) (start+193) (put (put w 30 n) 31 0) m := by
  have := bad.room
  have step := code.empty rv (put w 30 n)
  rw [if_neg (show put w 30 n 30 ≠ 0 from nonempty)] at step
  apply (hit.then_tail image (by decide) step).then_segment image (by decide)
  rw [code.data, show put w 30 n 5 = addr+8 from h.cursor bad.room,
    show rv.plus (addr+8) (2^64-8) = addr by simp only [rv, add]; omega]
  refine Link.Reaches.load (fun i lo hi => bad.mapped i lo (by omega)) null ?_
  exact Link.Reaches.tail _ _ _ _

private theorem excess {ptr : Nat} (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+67) w m)
    (h : LoopState base caller v w addr left physical) (small : physical ≤ 4000000)
    (item : WitnessItem domain m addr ptr n) (bound : n ≤ 4000000)
    (over : 4000000 < physical + itemSize n) :
    ∃ k t, Link.AtPC text domain s k (start+193) t m ∧ Fixed base caller t := by
  obtain ⟨_, step⟩ := code.measure image hit (h.cursor item.room) h.threshold h.cap item bound
  let t := put (put w 30 n) 31 (if n < 253 then 1 else if n ≤ 65535 then 3 else 5)
  have total : loopSum rv t 29 = physical + itemSize n := by
    change add (add n (w 29)) (if n < 253 then 1 else if n ≤ 65535 then 3 else 5) = _
    rw [h.subtotal]
    unfold itemSize add
    split <;> first | omega | split <;> omega
  have branch := code.total rv t
  dsimp only at branch
  rw [total, show t 7 = 4000001 from h.limit, if_pos (by omega)] at branch
  refine ⟨_, _, step.then_tail image (by decide) branch, h.sp, ?_⟩
  intro i quiet ne free
  have temp : i ≠ 29 ∧ i ≠ 30 ∧ i ≠ 31 := by
    simp [volatile] at quiet
    simp [slots] at free
    omega
  simp only [loopSum, t, put, temp, ↓reduceIte]
  exact h.held i quiet ne free

theorem LoopCode.rejectItem (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+67) w m)
    (h : LoopState base caller v w addr left physical) (small : physical ≤ 4000000)
    (bad : BadItem domain m addr physical n) :
    ∃ k t, Link.AtPC text domain s k (start+193) t m ∧ Fixed base caller t := by
  have step := lengthTest code image hit h bad
  by_cases large : 4000000 < n
  · rw [if_pos large] at step
    exact ⟨_, _, step, h.toFixed.write 30 n (by decide)⟩
  rw [if_neg large] at step
  by_cases missing : n ≠ 0 ∧ readLE m 8 addr = 0
  · exact ⟨_, _, nullData code image step h bad missing.1 missing.2,
      (h.toFixed.write 30 n (by decide)).write 31 0 (by decide)⟩
  have item : WitnessItem domain m addr (readLE m 8 addr) n :=
    ⟨bad.mapped, bad.room, rfl, bad.length, fun live null => missing ⟨live, null⟩⟩
  exact excess code image hit h small item (Nat.le_of_not_gt large)
    ((bad.bad.resolve_left large).resolve_left missing)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
