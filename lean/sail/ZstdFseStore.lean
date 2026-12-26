import ZstdFseStoreCode
import RegScript.ZstdFse

/-! The header encodes a signed frequency as its value plus one.
    Both -1 and +1 consume one slot, but only zero starts a skip run.
    The skip loop rejoins the nonzero path at the shared count move. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def frequencyAddr (w : Registers) := w 20 + 2 * w 13
def frequencyBits (v : Nat) := if v = 0 then 65535 else v-1
def frequencyDebit (v : Nat) := if v = 0 then 1 else v-1

def storedFrequency (w : Registers) (m : RAM) :=
  storeLE m 2 (frequencyAddr w) (frequencyBits (w 23))

structure StoreBounds (w : Registers) : Prop where
  room : w 13 < w 15
  alphabet : w 15 ≤ 53
  nonzero : w 14 ≤ w 13
  live : 0 < w 19
  remaining : w 19 ≤ 512
  value : w 23 ≤ w 19+1
  table : w 20+106 ≤ 2^64

structure StoredFrequency (w t : Registers) : Prop where
  count : t 22 = w 13+1
  index : t 13 = if w 23 = 1 then frequencyAddr w else w 13+1
  nonzero : t 14 = if w 23 = 1 then w 14 else w 14+1
  remaining : t 19 = w 19 - frequencyDebit (w 23)
  kept : ∀ i, i ≠ 11 → i ≠ 13 → i ≠ 14 → i ≠ 19 → i ≠ 22 → t i = w i

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w t : Registers} {fuel start build : Nat}

theorem StoreBounds.inside (h : StoreBounds w) :
    w 20 ≤ frequencyAddr w ∧ frequencyAddr w + 2 ≤ w 20 + 106 := by
  have := h.room
  have := h.alphabet
  unfold frequencyAddr
  omega

theorem storedFrequency.read (h : StoreBounds w) :
    readLE (storedFrequency w m) 2 (frequencyAddr w) = frequencyBits (w 23) := by
  have := h.value
  have := h.remaining
  apply read_store
  unfold frequencyBits
  split <;> omega

theorem storedFrequency.keep {i : Nat} (away : i < frequencyAddr w ∨ frequencyAddr w+2 ≤ i) :
    storedFrequency w m i = m i :=
  store_outside _ _ _ _ _ away

theorem StoreBounds.debit (h : StoreBounds w) :
    frequencyDebit (w 23) ≤ w 19 ∧ (frequencyDebit (w 23) = 0 ↔ w 23 = 1) := by
  have := h.live
  have := h.value
  unfold frequencyDebit
  split <;> omega

/-- The machine debit is exactly the mass used by ZstdFse.totals,
    counting a rare symbol as one tail slot and a skip as zero. -/
theorem StoredFrequency.mass (out : StoredFrequency w t) (h : StoreBounds w) :
    t 19 + (w 23 - 1 + ZstdFse.tailSlot (w 23)) = w 19 := by
  have cost : w 23 - 1 + ZstdFse.tailSlot (w 23) = frequencyDebit (w 23) := by
    unfold ZstdFse.tailSlot frequencyDebit
    split <;> omega
  rw [out.remaining, cost, Nat.sub_add_cancel h.debit.1]

private theorem overwriteReg (r : Registers) (i x y : Nat) :
    put (put r i x) i y = put r i y := by
  funext j
  by_cases eq : j = i <;> simp [put, eq]

private theorem increment {x : Nat} (h : x ≤ 53) : rv.addWord x 1 = x+1 := by
  change addw x 1 = _
  rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]

private def signedFrequency (v : Nat) := if v = 0 then 2^64-1 else v-1

private theorem decrement {v : Nat} (h : v ≤ 513) :
    rv.addWord v (2^64-1) = signedFrequency v := by
  by_cases zero : v = 0
  · subst v; rfl
  have step : (v + (2^64-1)) % 2^32 = v-1 := by omega
  simp only [rv, addw, step, signedFrequency, if_neg zero]
  rw [sx, if_pos (by omega)]

private theorem stride (h : StoreBounds w) :
    rv.plus (w 20) (rv.right (rv.left (w 13) 32) 31) = frequencyAddr w := by
  have := h.room
  have := h.alphabet
  have := h.table
  change add _ (slli _ _ >>> _) = _
  rw [add, slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, frequencyAddr]
  omega

private def written (w : Registers) (x : Nat) :=
  put (put (put w 22 (w 13+1)) 13 (frequencyAddr w)) 11 x

private theorem writeFrequency (code : StoreCode (loadLinked text 0) start build)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+152) w m)
    (h : StoreBounds w) :
    Link.AtPC text domain s (fuel+7) (if w 23 = 1 then start+166 else start+159)
      (written w (signedFrequency (w 23))) (storedFrequency w m) := by
  have := h.room
  have := h.alphabet
  have := h.value
  have := h.remaining
  have := h.table
  have := h.inside
  have bits : rv.half (signedFrequency (w 23)) = frequencyBits (w 23) := by
    change _ % 65536 = _
    unfold signedFrequency frequencyBits
    split <;> omega
  have zero : signedFrequency (w 23) = 0 ↔ w 23 = 1 := by
    unfold signedFrequency
    split <;> omega
  apply hit.then_segment image (k := 7) (by decide)
  rw [code.write]
  dsimp only
  rw [stride h, increment (by omega), decrement (by omega), overwriteReg, overwriteReg,
    show rv.plus (frequencyAddr w) 0 = frequencyAddr w from Nat.mod_eq_of_lt (by omega)]
  apply Link.Reaches.store bits
  simp only [zero]
  split <;> exact Link.Reaches.tail _ _ _ _

/-- Both the skip loop and the nonzero path copy s6 into the count register. -/
theorem StoreCode.advance (code : StoreCode (loadLinked text 0) start build)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+163) w m)
    (count : w 22 < 2^64) :
    if w 19 = 0 then Link.AtPC text domain s (fuel+3) (start+183) (put w 13 (w 22)) m
    else Link.AtPC text domain s (fuel+2) (start+68) (put w 13 (w 22)) m := by
  have latch := code.latch rv w
  rw [show rv.plus (w 22) 0 = w 22 from Nat.mod_eq_of_lt count] at latch
  split
  · next done =>
    rw [if_neg (fun ne => ne done)] at latch
    exact (hit.then_tail image (by decide) latch).then_tail image (by decide) (code.exit rv _)
  · next live =>
    rw [if_pos live] at latch
    exact hit.then_tail image (by decide) latch

private theorem chooseDebit (code : StoreCode (loadLinked text 0) start build)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+159) (written w (signedFrequency (w 23))) m) :
    ∃ k, k ≤ 2 ∧ Link.AtPC text domain s (fuel+k) (start+161)
      (written w (frequencyDebit (w 23))) m := by
  let r := written w (signedFrequency (w 23))
  have branch := code.choose rv r
  rw [show r 23 = w 23 from rfl] at branch
  by_cases rare : w 23 = 0
  · rw [if_neg (fun ne => ne rare)] at branch
    have one := (hit.then_tail image (by decide) branch).then_tail image (by decide) (code.one rv r)
    have eq : put r 11 (rv.plus 0 1) = written w (frequencyDebit (w 23)) := by
      unfold r written
      rw [overwriteReg, frequencyDebit, if_pos rare]
      rfl
    rw [eq] at one
    exact ⟨2, by decide, one⟩
  rw [if_pos rare] at branch
  have same : frequencyDebit (w 23) = signedFrequency (w 23) := by
    rw [frequencyDebit, signedFrequency, if_neg rare, if_neg rare]
  rw [same]
  exact ⟨1, by decide, hit.then_tail image (by decide) branch⟩

private def charged (w : Registers) :=
  put (put (written w (frequencyDebit (w 23))) 19 (w 19 - frequencyDebit (w 23))) 14 (w 14+1)

private theorem charge (code : StoreCode (loadLinked text 0) start build)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+159) (written w (signedFrequency (w 23))) m)
    (h : StoreBounds w) :
    ∃ k, k ≤ 4 ∧ Link.AtPC text domain s (fuel+k) (start+163) (charged w) m := by
  obtain ⟨k, small, active⟩ := chooseDebit code image hit
  have := h.nonzero
  have := h.room
  have := h.alphabet
  have := h.remaining
  have := h.debit.1
  have sub : rv.subWord (w 19) (frequencyDebit (w 23)) = w 19 - frequencyDebit (w 23) := by
    change subw _ _ = _
    unfold subw sx
    split <;> omega
  let r := written w (frequencyDebit (w 23))
  have debit := code.debit rv r
  rw [show r 19 = w 19 from rfl, show r 11 = frequencyDebit (w 23) from rfl,
    show r 14 = w 14 from rfl, sub, increment (by omega)] at debit
  refine ⟨k+2, by omega, ?_⟩
  rw [← Nat.add_assoc]
  exact active.then_tail image (by decide) debit

theorem StoreCode.run (code : StoreCode (loadLinked text 0) start build)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+152) w m)
    (h : StoreBounds w) :
    ∃ n t, n ≤ 14 ∧ StoredFrequency w t ∧ Link.AtPC text domain s (fuel+n)
      (if w 23 = 1 then start+166 else if t 19 = 0 then start+183 else start+68)
      t (storedFrequency w m) := by
  have write := writeFrequency code image hit h
  by_cases skip : w 23 = 1
  · rw [if_pos skip] at write
    refine ⟨7, written w (signedFrequency (w 23)), by decide,
      ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [if_pos skip]; rfl
    · rw [if_pos skip]; rfl
    · rw [h.debit.2.mpr skip, Nat.sub_zero]; rfl
    · intro i a b _ _ e
      simp only [written, put, a, b, e, ↓reduceIte]
    · rw [if_pos skip]; exact write
  rw [if_neg skip] at write
  obtain ⟨k, small, done⟩ := charge code image write h
  let t := put (charged w) 13 (w 13+1)
  have res : StoredFrequency w t := by
    refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · rw [if_neg skip]; rfl
    · rw [if_neg skip]; rfl
    intro i a b c d e
    simp only [t, charged, written, put, a, b, c, d, e, ↓reduceIte]
  have := h.room
  have := h.alphabet
  have next := code.advance image done (by change w 13+1 < _; omega)
  by_cases full : (charged w) 19 = 0
  · rw [if_pos full] at next
    refine ⟨7+k+3, t, by omega, res, ?_⟩
    rw [if_neg skip, if_pos (show t 19 = 0 from full), ← Nat.add_assoc, ← Nat.add_assoc]
    exact next
  rw [if_neg full] at next
  refine ⟨7+k+2, t, by omega, res, ?_⟩
  rw [if_neg skip, if_neg (show t 19 ≠ 0 from full), ← Nat.add_assoc, ← Nat.add_assoc]
  exact next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
