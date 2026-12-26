import ZstdEmitEntry

/-! Resolve the active host call or inline store. The memcpy branch
  additionally needs disjoint source and destination spans. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start fuel dst src kind offset : Nat}

private theorem narrow {n : Nat} (small : n ≤ 131072) : rv.right (rv.left n 32) 32 = n := by
  change slli n 32 >>> 32 = n
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem TransferCode.rleCall (code : TransferCode (loadLinked text 0) start)
    (entry : EntryCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m)
    (h : Resident domain w m dst src 1 offset) (mapped : Mapped domain 1 src)
    (source : w 2 ≤ src) (away : src < w 11+8 ∨ w 11+12 ≤ src)
    (bound : dst+offset+w 13 ≤ 2^64) (output : Mapped domain (w 13) (dst+offset)) :
    ∃ r, Fixed w r ∧ Link.FillCall domain r (start+231) ∧
      r 10 = dst+offset ∧ r 11 = (m src).toNat ∧ r 12 = w 13 ∧
      Link.AtPC text domain s (fuel+37) 49153 r (advancedAt w m offset) := by
  have srcFit : src < 2^64 := h.ptr ▸ read_fits _ 8 _
  have := h.positive
  obtain ⟨r, regs, target, mode, check⟩ := entry.selectKind image hit h (by omega)
  rw [if_neg (by decide)] at check
  have step := code.rle rv r
  dsimp only at step
  rw [mode, show rv.plus 0 1 = 1 from rfl, if_neg (by simp)] at step
  have next := check.then_tail image (by decide) step
  let t := put r 12 1
  let val := (m src).toNat
  let u := put (put (put (put t 11 src) 11 val) 12 (rv.left (w 13) 32)) 12 (w 13)
  have prepared : Link.AtPC text domain s (fuel+35) (start+229) u (advancedAt w m offset) := by
    apply next.then_segment image (k := 4) (by decide)
    rw [code.fill, show put r 12 1 9 = w 12 from regs.lit,
      show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (h.fits 12)]
    refine Link.Reaches.load (fun i lo hi => h.literals i lo (by omega)) h.ptrAfter ?_
    rw [show rv.plus src 0 = src from Nat.mod_eq_of_lt srcFit]
    have load : readLE (advancedAt w m offset) 1 src = val := by
      rw [readLE, advancedAt, store_outside _ _ _ _ _ away, h.keep src source]
      simp [readLE, val]
    refine Link.Reaches.load mapped load ?_
    dsimp only
    rw [show put r 12 1 8 = w 13 from regs.count, narrow (Nat.le_of_add_right_le h.size)]
    exact Link.Reaches.tail _ _ _ _
  have call := prepared.then_tail image (by decide) (Replay.direct_call code.memset _)
  refine ⟨_, ?_, ?_, ?_, rfl, rfl, call⟩
  · exact (((((regs.temp 12 _ rfl).temp 11 _ rfl).temp 11 _ rfl).temp 12 _ rfl).temp 12 _ rfl).link _
  · refine ⟨rfl, ?_, ?_⟩
    · change r 10+w 13 ≤ _
      rw [target]; exact bound
    change Mapped domain (w 13) (r 10)
    rw [target]; exact output
  exact target

theorem TransferCode.rawRoute (code : TransferCode (loadLinked text 0) start)
    (entry : EntryCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m)
    (h : Resident domain w m dst src 0 offset) (fits : dst+offset < 2^64) :
    ∃ t, Fixed w t ∧ t 10 = dst+offset ∧ t 11 = src ∧ t 18 = 1 ∧
      Link.AtPC text domain s (fuel+32) (if w 13 ≠ 1 then start+349 else start+235)
        t (advancedAt w m offset) := by
  obtain ⟨r, regs, target, _, check⟩ := entry.selectKind image hit h fits
  rw [if_pos rfl] at check
  refine ⟨_, (regs.temp 11 src rfl).copy 1, target, rfl, rfl, ?_⟩
  apply check.then_segment image (k := 3) (by decide)
  rw [code.raw, regs.lit, show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (h.fits 12)]
  refine Link.Reaches.load (fun i lo hi => h.literals i lo (by omega)) h.ptrAfter ?_
  dsimp only
  rw [regs.count, show rv.plus 0 1 = 1 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem TransferCode.rawCall (code : TransferCode (loadLinked text 0) start)
    (entry : EntryCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m)
    (h : Resident domain w m dst src 0 offset) (fits : dst+offset < 2^64) (many : w 13 ≠ 1) :
    ∃ t, Fixed w t ∧ t 1 = address (start+354) ∧ t 10 = dst+offset ∧ t 11 = src ∧
      t 12 = w 13 ∧ t 18 = w 13 ∧ Link.AtPC text domain s (fuel+37) 49152 t (advancedAt w m offset) := by
  obtain ⟨r, regs, target, base, _, route⟩ := code.rawRoute entry image hit h fits
  rw [if_pos many] at route
  have copy := code.copy rv r
  dsimp only at copy
  rw [regs.count, narrow (Nat.le_of_add_right_le h.size), show rv.plus (w 13) 0 = w 13 from Nat.mod_eq_of_lt (h.fits 13)] at copy
  have ready := route.then_tail image (by decide) copy
  have call := ready.then_tail image (by decide) (Replay.direct_call code.memcpy _)
  refine ⟨_, ?_, rfl, ?_, ?_, rfl, rfl, call⟩
  · exact (((regs.temp 12 _ rfl).copy _).temp 12 _ rfl).link _
  · exact target
  exact base

theorem TransferCode.inlineByte (code : TransferCode (loadLinked text 0) start)
    (entry : EntryCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m)
    (h : Resident domain w m dst src 0 offset) (fits : dst+offset < 2^64)
    (one : w 13 = 1) (mapped : Mapped domain 1 src)
    (source : w 2 ≤ src) (away : src < w 11+8 ∨ w 11+12 ≤ src) :
    ∃ t, Fixed w t ∧ t 18 = w 13 ∧ Link.AtPC text domain s (fuel+35) (start+354) t
      (storeLE (advancedAt w m offset) 1 (dst+offset) (m src).toNat) := by
  have srcFit : src < 2^64 := h.ptr ▸ read_fits _ 8 _
  obtain ⟨r, regs, target, base, hold, route⟩ := code.rawRoute entry image hit h fits
  rw [if_neg (by simp [one])] at route
  refine ⟨_, regs.temp 11 (m src).toNat rfl, hold.trans one.symm, ?_⟩
  apply route.then_segment image (k := 3) (by decide)
  rw [code.byte, base, show rv.plus src 0 = src from Nat.mod_eq_of_lt srcFit]
  have val : readLE (advancedAt w m offset) 1 src = (m src).toNat := by
    rw [readLE, advancedAt, store_outside _ _ _ _ _ away, h.keep src source]
    simp [readLE]
  refine Link.Reaches.load mapped val ?_
  rw [target, show rv.plus (dst+offset) 0 = dst+offset from Nat.mod_eq_of_lt fits,
    show rv.byte (m src).toNat = (m src).toNat from Nat.mod_eq_of_lt (m src).toNat_lt]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
