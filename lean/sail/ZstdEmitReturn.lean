import ZstdEmitEntry

/-! Complete a resident literal-only copy. A raw copy advances the
  plain pointer. Both cases exhaust the literal count and return true. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m a : RAM} {start fuel dst src kind pc offset : Nat}

def drained (w : Registers) (a : RAM) := storeLE a 4 (w 12+12) 0
def shifted (w : Registers) (src : Nat) (a : RAM) := storeLE a 8 (w 12) (src+w 13)

structure Live (w : Registers) (m a : RAM) : Prop where
  stack : ∀ i, sp w+8 ≤ i → i < w 2 → a i = saved w m i
  count : readLE a 4 (w 12+12) = w 13

theorem liveAfter (h : Resident domain w m dst src kind offset)
    (stack : ∀ i, sp w+8 ≤ i → i < w 2 → a i = advancedAt w m offset i)
    (lit : ∀ i, w 12 ≤ i → i < w 12+16 → a i = advancedAt w m offset i) :
    Live w m a ∧ readLE a 8 (w 12) = src := by
  have := h.separate
  refine ⟨⟨?_, ?_⟩, (read_same _ _ (fun i lo hi => lit i lo (by omega))).trans h.ptrAfter⟩
  · intro i lo hi
    rw [stack i lo hi, advancedAt, store_outside _ _ _ _ _ (by omega)]
  refine Eq.trans (read_same _ _ ?_) h.count
  intro i lo hi
  rw [lit i (by omega) (by omega), advancedAt, store_outside _ _ _ _ _ (by omega), h.keep i (by omega)]

theorem ReturnCode.finish (code : ReturnCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Resident domain w m dst src kind offset) (link : w 1 = address pc)
    (fixed : Fixed w t) (live : Live w m a)
    (hit : Link.AtPC text domain s fuel (start+357) t a) :
    ∃ r, Preserved w r ∧ r 10 = 1 ∧ Link.AtPC text domain s (fuel+19) pc r (drained w a) := by
  have := h.bounds
  have := h.size
  have := h.separate
  have := h.top
  have val : rv.signed 32 (w 13) = w 13 := by
    change sx _ _ = _
    rw [sx, if_pos (by omega)]
  have sub : rv.subWord (w 13) (w 13) = 0 := by
    change subw _ _ = _
    rw [subw, show w 13+2^64-w 13 = 2^64 by omega]
    rfl
  let u := put (put t 10 (w 13)) 10 0
  have drainedAt : Link.AtPC text domain s (fuel+3) (start+360) u (drained w a) := by
    apply hit.then_segment image (k := 3) (by decide)
    rw [code.drain, fixed.lit,
      show rv.plus (w 12) 12 = w 12+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.literals i (by omega) (by omega)) live.count ?_
    dsimp only
    rw [val, fixed.count, sub]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have result := code.result rv u
  rw [show u 20 = 1 from fixed.flag, show rv.plus 1 0 = 1 from rfl] at result
  have pop := drainedAt.then_tail image (by decide) result
  have kept := ((fixed.temp 10 (w 13) rfl).temp 10 0 rfl).temp 10 1 rfl
  apply code.pop.run image pop (by rw [kept.stack, h.top]) (h.fits 2) link
    (by decide) (by decide) (by decide) kept.kept
  intro x mem
  have := inside x mem
  have := (show ∀ y ∈ slots, 8 ≤ y.2 by decide) x mem
  rw [kept.stack]
  refine ⟨inside x mem, fun i lo hi => h.stack i (by omega) (by omega), ?_⟩
  refine Eq.trans (read_same _ _ ?_) (Link.saved_words (size := 112) (base := sp w)
    (m := m) h.fits inside (by decide) x mem)
  intro i lo hi
  rw [drained, store_outside _ _ _ _ _ (by omega), live.stack i (by omega) (by omega)]
  rfl

theorem ReturnCode.afterCopy (code : ReturnCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Resident domain w m dst src 0 offset) (link : w 1 = address pc)
    (fixed : Fixed w t) (len : t 18 = w 13) (bound : src+w 13 < 2^64)
    (live : Live w m a) (ptr : readLE a 8 (w 12) = src)
    (hit : Link.AtPC text domain s fuel (start+354) t a) :
    ∃ r, Preserved w r ∧ r 10 = 1 ∧
      Link.AtPC text domain s (fuel+22) pc r (drained w (shifted w src a)) := by
  have := h.separate
  let u := put (put t 10 src) 10 (src+w 13)
  have advancedAt : Link.AtPC text domain s (fuel+3) (start+357) u (shifted w src a) := by
    apply hit.then_segment image (k := 3) (by decide)
    rw [code.copied, fixed.lit,
      show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (h.fits 12)]
    refine Link.Reaches.load (fun i lo hi => h.literals i lo (by omega)) ptr ?_
    dsimp only
    rw [len, show rv.plus src (w 13) = src+w 13 from Nat.mod_eq_of_lt bound]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  apply code.finish image h link ((fixed.temp 10 src rfl).temp 10 _ rfl) _ advancedAt
  refine ⟨?_, (read_same _ _ ?_).trans live.count⟩
  · intro i lo hi
    rw [shifted, store_outside _ _ _ _ _ (by omega), live.stack i lo hi]
  exact fun i lo hi => store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
