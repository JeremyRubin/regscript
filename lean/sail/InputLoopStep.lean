import InputLoopSize

/-! Keep the live verifier arguments and physical subtotal at every
  turn. The cursor may wrap after the final descriptor. A descriptor
  is only dereferenced when its complete sixteen bytes fit. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w t caller : Registers} {base start fuel addr n physical left : Nat}

structure LoopState (base : Nat) (caller v w : Registers) (addr left physical : Nat) : Prop
    extends Fixed base caller w where
  args : ∀ i ∈ [10,11,12,13,15,16,28], w i = v i
  cursor : addr+16 ≤ 2^64 → w 5 = addr+8
  threshold : w 6 = 253
  limit : w 7 = 4000001
  subtotal : w 29 = physical
  cap : w 14 = 4000000
  count : w 17 = left

private theorem initial (small : left ≤ 2) :
    rv.plus (left+2) (2^64-2) = left :=
  (show ∀ k : Fin 3, rv.plus (k.val+2) (2^64-2) = k.val by decide +kernel) ⟨left, by omega⟩

private theorem decrement (small : left < 2) :
    rv.plus (left+1) (2^64-1) = left :=
  (show ∀ k : Fin 2, rv.plus (k.val+1) (2^64-1) = k.val by decide +kernel) ⟨left, small⟩

theorem LoopCode.enter (code : LoopCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+63) v m) (fixed : Fixed base caller v)
    (top : v 7 = 0x3d1000) (cap : v 14 = 4000000)
    (count : v 13 = left+2) (small : left ≤ 2) :
    ∃ w, Link.AtPC text domain s (fuel+4) (start+67) w m ∧
      LoopState base caller v w (v 12+32) left (v 29) := by
  refine ⟨_, hit.then_tail image (by decide) (code.setup rv v),
    ⟨?_, ?_, ?_, rfl, ?_, rfl, cap, ?_⟩⟩
  · unfold loopSetup
    iterate 4 refine Fixed.write ?_ _ _ (by decide)
    exact fixed
  · intro i mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro room
    change add (v 12) 40 = _
    rw [Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  · have reg (op : Alu) : loopSetup op v 7 = op.plus 0x3d1000 (2^64-1791) :=
      congrArg (fun x => op.plus x (2^64-1791)) top
    exact (reg rv).trans (by decide)
  have reg (op : Alu) : loopSetup op v 17 = op.plus (left+2) (2^64-2) :=
    congrArg (fun x => op.plus x (2^64-2)) count
  exact (reg rv).trans (initial small)

private def measured (w : Registers) (n : Nat) :=
  put (put w 30 n) 31 (if n < 253 then 1 else if n ≤ 65535 then 3 else 5)

private theorem amount (before : w 29 = physical) (enough : physical + itemSize n ≤ 4000000) :
    loopSum rv (measured w n) 29 = physical + itemSize n := by
  change add (add n (w 29)) (if n < 253 then 1 else if n ≤ 65535 then 3 else 5) = _
  rw [before]
  unfold itemSize at *
  unfold add
  omega

private theorem LoopState.more (h : LoopState base caller v w addr (left+1) physical)
    (cursor : w 5 = addr+8) (enough : physical + itemSize n ≤ 4000000) (small : left < 2) :
    LoopState base caller v (loopAdvance rv (loopSum rv (measured w n)))
      (addr+16) left (physical + itemSize n) := by
  have subtotal (op : Alu) : loopAdvance op (loopSum op (measured w n)) 29 =
      loopSum op (measured w n) 29 := rfl
  refine ⟨⟨h.sp, ?_⟩, ?_, ?_, h.threshold, h.limit, (subtotal rv).trans (amount h.subtotal enough),
    h.cap, ?_⟩
  · intro i quiet ne free
    have temp : i ≠ 5 ∧ i ≠ 29 ∧ i ≠ 17 ∧ i ≠ 30 ∧ i ≠ 31 := by
      simp [volatile] at quiet
      simp [slots] at free
      omega
    simp only [loopAdvance, loopSum, measured, put, temp, ↓reduceIte]
    exact h.held i quiet ne free
  · intro i mem
    refine Eq.trans ?_ (h.args i mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro room
    change add (w 5) 16 = _
    rw [cursor]
    exact (Nat.mod_eq_of_lt (by omega : addr+8+16 < 2^64)).trans (by omega)
  have reg (op : Alu) : loopAdvance op (loopSum op (measured w n)) 17 = op.plus (left+1) (2^64-1) :=
    congrArg (fun x => op.plus x (2^64-1)) h.count
  exact (reg rv).trans (decrement small)

theorem LoopCode.turn {ptr : Nat} (code : LoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+67) w m)
    (h : LoopState base caller v w addr (left+1) physical)
    (item : WitnessItem domain m addr ptr n)
    (enough : physical + itemSize n ≤ 4000000) (small : left < 2) :
    ∃ k t, Link.AtPC text domain s k (if left ≠ 0 then start+67 else start+85) t m ∧
      LoopState base caller v t (addr+16) left (physical + itemSize n) := by
  have := item.room
  have := itemSize.bounds n
  have cursor := h.cursor item.room
  obtain ⟨k, hit⟩ := code.measure image hit cursor h.threshold h.cap item (by omega)
  have total := code.total rv (measured w n)
  dsimp only at total
  rw [amount h.subtotal enough, show measured w n 7 = 4000001 from h.limit,
    if_neg (by omega)] at total
  have next := hit.then_tail image (by decide) total
  have more := h.more cursor enough small
  have branch := code.next rv (loopSum rv (measured w n))
  dsimp only at branch
  rw [more.count] at branch
  refine ⟨k+3+3, _, ?_, more⟩
  split <;> rename_i test
  · rw [if_pos test] at branch
    exact next.then_tail image (by decide) branch
  rw [if_neg test] at branch
  exact next.then_tail image (by decide) branch

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
