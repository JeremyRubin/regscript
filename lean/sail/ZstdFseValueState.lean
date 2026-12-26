import ZstdFseValueBits

/-! Cursor and reservoir after the frequency read. A byte is loaded
    exactly when an extra bit is required and the low field uses the
    last cached bit. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open ZstdFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev NeedsExtra (w : Registers) := valueLow w ≥ threshold (w 19)
abbrev NeedsByte (w : Registers) := NeedsExtra w ∧ pendingBits w = 0
abbrev ValueShort (w : Registers) := NeedsByte w ∧ (w 9 = 0 ∨ w 24 = 0)

def valueBytes (w : Registers) := if NeedsByte w then 1 else 0
def valueBits (w : Registers) := if NeedsByte w then 8 else pendingBits w
def valuePayload (w : Registers) (m : RAM) :=
  if NeedsByte w then (m (w 24)).toNat else valueRest w

def valueExtra (w : Registers) (m : RAM) :=
  decide (NeedsExtra w ∧ valuePayload w m % 2 ≠ 0)

def ValueKept (w t : Registers) :=
  ∀ i, i ≠ 9 → i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 23 → i ≠ 25 → i ≠ 30 → t i = w i

structure ValueCursor (w t : Registers) : Prop where
  pointer : t 21 = (w 24 + valueBytes w) % 2^64
  remaining : t 9 = w 9 - valueBytes w
  diff : t 25 = threshold (w 19) + 2
  kept : ValueKept w t

structure ValueReady (w : Registers) (m : RAM) (t : Registers) : Prop extends ValueCursor w t where
  value : t 23 = readCount (w 19) (valueLow w) (valueExtra w m)
  data : t 18 = if NeedsExtra w then valuePayload w m / 2 else valuePayload w m
  count : t 30 = if NeedsExtra w then valueBits w - 1 else valueBits w

variable {w t : Registers} {m : RAM}

theorem ValueReady.bound (out : ValueReady w m t) (h : ValueInput w) :
    t 23 ≤ t 19 + 1 ∧ t 23 - 1 + tailSlot (t 23) ≤ t 19 := by
  rw [out.value, out.kept 19 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  exact (readCount_bound h.live h.lowFits (valueExtra w m)).2.2

theorem ValueInput.pending (h : ValueInput w) : pendingBits w < 8 := by
  have := h.tight
  unfold pendingBits
  omega

theorem ValueInput.payload (h : ValueInput w) (m : RAM) :
    valuePayload w m < 2^valueBits w := by
  unfold valuePayload valueBits
  split
  · exact (m (w 24)).toNat_lt
  · exact h.restFits

theorem ValueInput.extraBits (h : ValueInput w) (need : NeedsExtra w) :
    1 ≤ valueBits w ∧ valueBits w ≤ 8 := by
  have := h.pending
  unfold valueBits
  split
  · omega
  next no =>
    have nz : pendingBits w ≠ 0 := fun eq => no ⟨need,eq⟩
    omega

theorem ValueReady.reservoir (out : ValueReady w m t) (h : ValueInput w) :
    t 30 < 8 ∧ t 18 < 2 ^ t 30 := by
  rw [out.data,out.count]
  have fits := h.payload m
  by_cases need : NeedsExtra w
  · obtain ⟨lo,hi⟩ := h.extraBits need
    rw [if_pos need,if_pos need,Nat.div_lt_iff_lt_mul (by decide : 0 < 2),
      ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel lo]
    exact ⟨by omega, fits⟩
  · have no : ¬NeedsByte w := fun q => need q.1
    rw [if_neg need, if_neg need]
    exact ⟨by rw [valueBits,if_neg no]; exact h.pending, fits⟩

structure ValuePrepared (w : Registers) (m : RAM) (t : Registers) : Prop extends ValueCursor w t where
  low : t 23 = valueLow w
  data : t 18 = valuePayload w m
  count : t 30 = valueBits w

private theorem Extracted.size (a : Extracted w t) : t 9 = w 9 :=
  a.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Extracted.ptr (a : Extracted w t) : t 24 = w 24 :=
  a.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Extracted.retained (a : Extracted w t) : ValueKept w t :=
  fun i _ => a.kept i

theorem Extracted.cached (a : Extracted w t) (m : RAM) (no : ¬NeedsByte w) :
    ValuePrepared w m (put t 21 (rv.plus (t 24) 0)) := by
  refine ⟨⟨?_, ?_, a.diff, ?_⟩, a.low, ?_, ?_⟩
  · change rv.plus (t 24) 0 = _
    rw [a.ptr, valueBytes, if_neg no]
    rfl
  · rw [valueBytes,if_neg no]
    exact a.size
  · intro i b c d e f g j
    rw [put,if_neg e]
    exact a.retained i b c d e f g j
  · rw [valuePayload,if_neg no]
    exact a.data
  · rw [valueBits,if_neg no]
    exact a.count

private theorem fetchFields (op : Alu) (t : Registers) (x : Nat) :
    let u := fetchRegs op (put t 11 0) x
    u 21 = op.plus (t 24) 1 ∧ u 9 = op.plus (t 9) (2^64-1) ∧ u 25 = t 25 ∧
    u 23 = t 23 ∧ u 18 = op.join (t 18) x ∧ u 30 = op.plus 0 8 ∧ ValueKept t u := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i b c d e f g j
  simp only [fetchRegs,put,b,c,d,e,j,↓reduceIte]

theorem Extracted.loaded (a : Extracted w t) (h : ValueInput w) (m : RAM)
    (load : NeedsByte w) (size : w 9 ≠ 0) :
    ValuePrepared w m (fetchRegs rv (put t 11 0) (m (w 24)).toNat) := by
  obtain ⟨ptr,len,diff,low,data,count,keep⟩ := fetchFields rv t (m (w 24)).toNat
  refine ⟨⟨?_,?_,diff.trans a.diff,?_⟩,low.trans a.low,?_,?_⟩
  · rw [ptr,a.ptr,valueBytes,if_pos load]
    rfl
  · have := h.size
    rw [len,a.size,valueBytes,if_pos load]
    simp only [rv,add]
    omega
  · intro i b c d e f g j
    exact (keep i b c d e f g j).trans (a.retained i b c d e f g j)
  · have clean := h.restFits
    rw [load.2,Nat.pow_zero] at clean
    rw [data,a.data,show valueRest w = 0 by omega,valuePayload,if_pos load]
    exact Nat.zero_or _
  · rw [count,valueBits,if_pos load]
    rfl

theorem ValuePrepared.short (p : ValuePrepared w m t) (short : ¬NeedsExtra w) :
    ValueReady w m t := by
  refine ⟨p.toValueCursor,?_,by rw [if_neg short]; exact p.data,
    by rw [if_neg short]; exact p.count⟩
  rw [readCount, if_neg (fun h => short h.1)]
  exact p.low

private theorem consumedFields (op : Alu) (t : Registers) :
    let b := bitRegs op t
    let u := if b 11 = 0 then b else adjustRegs op b
    let y := op.subWord (op.leftWord (t 5) (t 22)) (t 25)
    u 21 = t 21 ∧ u 9 = t 9 ∧ u 25 = t 25 ∧
    u 23 = (if op.mask (t 18) 1 = 0 then t 23 else op.addWord (op.plus y (t 23)) 2) ∧
    u 18 = op.shift (t 18) 1 ∧ u 30 = op.addWord (t 30) (2^64-1) ∧ ValueKept t u := by
  dsimp only
  rw [show bitRegs op t 11 = op.mask (t 18) 1 from rfl]
  split <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · intro i b c d e f g j
    simp only [bitRegs,put,c,d,j,↓reduceIte]
  · intro i b c d e f g j
    simp only [adjustRegs,bitRegs,put,c,d,f,j,↓reduceIte]

theorem ValuePrepared.extra (p : ValuePrepared w m t) (h : ValueInput w) (need : NeedsExtra w) :
    let b := bitRegs rv t
    ValueReady w m (if b 11 = 0 then b else adjustRegs rv b) := by
  obtain ⟨lo,hi⟩ := h.extraBits need
  have bound : valuePayload w m < 256 :=
    Nat.lt_of_lt_of_le (h.payload m) (Nat.pow_le_pow_right (by decide) hi)
  obtain ⟨ptr,len,diff,value,data,count,keep⟩ := consumedFields rv t
  refine ⟨⟨ptr.trans p.pointer,len.trans p.remaining,diff.trans p.diff,?_⟩,?_,?_,?_⟩
  · intro i a c d e f g j
    exact (keep i a c d e f g j).trans (p.kept i a c d e f g j)
  · have five : t 5 = w 5 := p.kept _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have width : t 22 = w 22 := p.kept _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [value, p.diff,p.low,p.data,five,width,adjustExact h,(extraShift bound).1]
    by_cases bit : valuePayload w m % 2 = 0
    · rw [if_pos bit,readCount,if_neg (by simp [valueExtra,bit])]
    · rw [if_neg bit,readCount,if_pos ⟨need,decide_eq_true ⟨need,bit⟩⟩]
  · rw [data,p.data,if_pos need]
    exact (extraShift bound).2
  · rw [count,p.count,if_pos need]
    exact extraDrop lo hi

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
