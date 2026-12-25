import ZstdSequenceRoom

/-! Advance Input past the mode byte. The linked block loads Frame.work
  before checking the two reserved bits, even on the rejecting path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def tableRAM (w : Registers) (m : RAM) :=
  storeLE (storeLE (prepared w m) 8 (sp w+192) (w 11+modeIndex w m+1))
    8 (sp w+200) (w 12-modeIndex w m-1)

structure ModeReady (w : Registers) (m : RAM) (t : Registers) : Prop extends Fixed w t where
  state : t 10 = w 10
  out : t 13 = w 13
  room : t 27 = matchRoom w m
  modes : t 20 = w 11+modeIndex w m
  count : t 26 = sequenceCount w m
  table : t 9 = readLE m 8 (w 10)
  byte : t 14 = modeByte w m

structure FirstTable (w : Registers) (m : RAM) (t : Registers) (start : Nat) : Prop
    extends Fixed w t where
  link : t 1 = address (start+165)
  state : t 10 = w 10
  data : t 11 = sp w+192
  table : t 12 = readLE m 8 (w 10)
  ll : t 13 = 0
  mode : t 14 = modeByte w m/64
  frame : t 18 = w 10
  out : t 8 = w 13
  work : t 9 = readLE m 8 (w 10)
  modes : t 20 = w 11+modeIndex w m
  count : t 26 = sequenceCount w m
  room : t 27 = matchRoom w m

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start table fuel : Nat}

theorem tableRAM.scratch (w : Registers) (m : RAM) : Scratch w m (tableRAM w m) :=
  ((prepared.scratch w m).store (by omega) (by omega) _).store (by omega) (by omega) _

theorem tableRAM.input (h : Input domain w) (present : modeIndex w m < w 12) :
    readLE (tableRAM w m) 8 (sp w+192) = w 11+modeIndex w m+1 ∧
    readLE (tableRAM w m) 8 (sp w+200) = w 12-modeIndex w m-1 := by
  have := h.range
  refine ⟨?_, read_store _ _ _ _ (by omega)⟩
  refine Eq.trans (read_same _ _ ?_) (read_store (prepared w m) _ _ _ (by omega))
  exact fun i lo hi => store_outside _ _ _ _ _ (by omega)

private theorem modeValues (op : Alu) (t : Registers) (x y : Nat) :
    modeRegs op t x y 11 = op.plus (t 20) 1 ∧ modeRegs op t x y 18 = op.plus (t 18) (2^64-1) ∧
    modeRegs op t x y 12 = op.mask x 3 := ⟨rfl, rfl, rfl⟩

theorem CountCode.readModes (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Input domain w) (regs : HasModes w m t)
    (present : modeIndex w m < w 12) (frame : Mapped domain 8 (w 10)) (above : w 2 ≤ w 10)
    (hit : Link.AtPC text domain s fuel (start+149) t (prepared w m)) :
    ∃ u, ModeReady w m u ∧ Link.AtPC text domain s (fuel+8)
      (if modeByte w m%4 ≠ 0 then start+502 else start+157) u (tableRAM w m) := by
  have := h.range
  have := h.top
  have := h.fits 2
  let x := modeByte w m
  let y := readLE m 8 (w 10)
  have work : readLE (prepared w m) 8 (w 10) = y :=
    read_same _ _ (fun i lo hi => (prepared.scratch w m).outside h.space i (.inr (by omega)))
  obtain ⟨cover, byte⟩ := h.load (prepared.scratch w m) _ present
  have fixed : Fixed w (modeRegs rv t x y) := by
    refine ⟨regs.stack, ?_⟩
    intro i q ne free
    have other : i ≠ 9 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 14 ∧ i ≠ 18 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [modeRegs, put, other, ↓reduceIte]
    exact regs.kept i q ne free
  refine ⟨_, ⟨fixed, regs.state, regs.out, regs.room, regs.modes, regs.count, rfl, rfl⟩, ?_⟩
  apply hit.then_segment image (k := 8) (by decide)
  rw [code.modes, regs.modes, regs.state,
    show rv.plus (w 11+modeIndex w m) 0 = w 11+modeIndex w m from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt (h.fits _)]
  refine Link.Reaches.load cover (show readLE _ _ _ = x from byte) (Link.Reaches.load frame work ?_)
  obtain ⟨ptr, len, reserved⟩ := modeValues rv t x y
  rw [regs.modes, show rv.plus (w 11+modeIndex w m) 1 = w 11+modeIndex w m+1 from
    Nat.mod_eq_of_lt (by omega)] at ptr
  rw [regs.left, show rv.plus (w 12-modeIndex w m) (2^64-1) = w 12-modeIndex w m-1 by
    simp only [rv, add]; omega] at len
  dsimp only
  rw [regs.stack, show rv.plus (sp w) 192 = sp w+192 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (sp w) 200 = sp w+200 from Nat.mod_eq_of_lt (by omega), reserved,
    show rv.mask x 3 = modeByte w m%4 from lowKind _]
  apply Link.Reaches.store ptr
  apply Link.Reaches.store len
  split <;> exact Link.Reaches.tail _ _ _ _

theorem CountCode.firstCall (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Input domain w) (regs : ModeReady w m t)
    (hit : Link.AtPC text domain s fuel (start+157) t (tableRAM w m)) :
    ∃ u, FirstTable w m u start ∧ Link.AtPC text domain s (fuel+8) table u (tableRAM w m) := by
  have := h.top
  have := h.fits 2
  have step := code.args rv t
  have setup := hit.then_tail image (by decide) step
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨_, ?_, call⟩
  have fixed : Fixed w (tableArgs rv t) := by
    refine ⟨regs.stack, ?_⟩
    intro i q ne free
    have other : i ≠ 8 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 18 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [tableArgs, put, other, ↓reduceIte]
    exact regs.kept i q ne free
  refine ⟨fixed.put (by decide) (by decide) _, rfl, regs.state, ?_, ?_, rfl, ?_, ?_, ?_,
    regs.table, regs.modes, regs.count, regs.room⟩
  · change rv.plus (t 2) 192 = _
    rw [regs.stack]; exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (t 9) 0 = _
    rw [regs.table]; exact Nat.mod_eq_of_lt (read_fits _ 8 _)
  · change rv.right (t 14) 6 = _
    rw [regs.byte]; exact Nat.shiftRight_eq_div_pow _ _
  · change rv.plus (t 10) 0 = _
    rw [regs.state]; exact Nat.mod_eq_of_lt (h.fits _)
  change rv.plus (t 13) 0 = _
  rw [regs.out]; exact Nat.mod_eq_of_lt (h.fits _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
