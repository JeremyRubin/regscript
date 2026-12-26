import ZstdFseWireRead

/-! Both field reads agree with the wire input. The second read consumes
    at most one bit, even when it requires fetching a new byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd ZstdFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {input : ByteArray} {base pos : Nat} {w t u : Registers} {m : RAM}

/-- At the threshold test, the next byte address is temporarily in x24. -/
private def afterLow (t : Registers) :=
  put (put (put t 21 (t 24)) 18 (valueRest t)) 30 (pendingBits t)

private theorem Frequency.lowWire (f : Frequency w m t u) (h : BitCursor input base pos w m) :
    valueLow t = bitRead input pos (t 22) ∧ BitCursor input base (pos + t 22) (afterLow t) m := by
  obtain ⟨_,low,rest⟩ := h.read f.field.size (width := t 22) (by rw [← f.field.available]; exact f.input.ready)
  rw [← f.field.word] at low rest
  rw [← f.field.available] at rest
  refine ⟨by rwa [valueLow,radix,← f.input.width],?_⟩
  apply h.advance (t := afterLow t) f.field.size f.field.next f.field.left _ f.input.pending
  · change valueRest t = _
    rwa [valueRest,radix,← f.input.width]
  · change pendingBits t + t 22 = _
    rw [pendingBits,Nat.sub_add_cancel f.input.ready,f.field.available]

private theorem Frequency.payloadWire (f : Frequency w m t u) :
    valueBytes t ≤ t 9 ∧ pendingBits t + 8 * valueBytes t = valueBits t ∧
      readLE m (valueBytes t) (t 24) * 2^pendingBits t + valueRest t = valuePayload t m := by
  unfold valuePayload valueBits valueBytes
  split
  · next need =>
    have nonempty : t 9 ≠ 0 := fun eq => f.valid ⟨need,.inl eq⟩
    have fits := f.input.restFits
    rw [need.2,Nat.pow_zero] at fits
    simp [readLE,need.2,show valueRest t = 0 by omega,show 1 ≤ t 9 by omega]
  simp [readLE]

private theorem Frequency.extraWire (f : Frequency w m t u)
    (h : BitCursor input base pos (afterLow t) m) :
    let more := decide (NeedsExtra t)
    let extra := if more then bitRead input pos 1 else 0
    pos + more.toNat ≤ 8 * input.size ∧ valueExtra t m = (extra != 0) ∧
      BitCursor input base (pos + more.toNat) u m := by
  dsimp only
  let k := (decide (NeedsExtra t)).toNat
  obtain ⟨size,available,word⟩ := f.payloadWire
  have enough : k ≤ valueBits t := by
    by_cases need : NeedsExtra t
    · simpa [k,need] using (f.input.extraBits need).1
    simp [k,need]
  obtain ⟨bound,bit,bits⟩ := h.read (n := valueBytes t) (width := k) size
    (show k ≤ pendingBits t + 8 * valueBytes t by rwa [available])
  change (readLE m _ (t 24) * 2^pendingBits t + valueRest t) % 2^k = _ at bit
  change (readLE m _ (t 24) * 2^pendingBits t + valueRest t) / 2^k =
    bitRead input (pos+k) (pendingBits t + 8 * valueBytes t - k) at bits
  rw [word] at bit
  rw [word,available] at bits
  have count : u 30 = valueBits t - k := by
    rw [f.out.count]
    by_cases need : NeedsExtra t <;> simp [k,need]
  refine ⟨bound,?_,?_⟩
  · by_cases need : NeedsExtra t
    · simp [k,need] at bit
      apply Bool.eq_iff_iff.mpr
      simp [valueExtra,need,bit]
    simp [valueExtra,need]
  have small : t 24 + valueBytes t < 2^64 := by
    have := h.fits
    have : t 24 = base + (input.size - t 9) := h.next
    have : t 9 ≤ input.size := h.left
    omega
  apply h.advance (n := valueBytes t) (width := k) size _ f.out.remaining _
    (f.out.reservoir f.input).1
  · rw [count,← bits,f.out.data]
    by_cases need : NeedsExtra t <;> simp [k,need]
  · rw [f.out.pointer,Nat.mod_eq_of_lt small]
    rfl
  · change u 30 + k = pendingBits t + 8 * valueBytes t
    rw [count,Nat.sub_add_cancel enough,available]

theorem Frequency.wire (f : Frequency w m t u) (h : BitCursor input base pos w m) :
    let width := (w 19+1).log2
    let low := bitRead input pos width
    let more := decide (ZstdFse.threshold (w 19) ≤ low)
    let extra := if more then bitRead input (pos+width) 1 else 0
    let stop := pos + width + more.toNat
    stop ≤ 8 * input.size ∧ valueLow t = low ∧ valueExtra t m = (extra != 0) ∧
      u 23 = ZstdFse.readCount (w 19) low (extra != 0) ∧ BitCursor input base stop u m := by
  obtain ⟨low,after⟩ := f.lowWire h
  obtain ⟨bound,extra,done⟩ := f.extraWire after
  have rem : t 19 = w 19 := by apply f.field.kept <;> decide
  have more : decide (threshold (w 19) ≤ valueLow t) = decide (NeedsExtra t) := by
    rw [← rem]
  dsimp only
  rw [← f.field.width,← low,more]
  exact ⟨bound,rfl,extra,by rw [f.value,extra],done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
