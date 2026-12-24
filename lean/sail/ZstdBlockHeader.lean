import ZstdBlockReturn

/-! Decode the first literal byte and select the width before loading
  any further bytes. The rejection path does not assume readable bytes
  beyond the supplied span. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Input (domain : Nat → Prop) (w : Registers) : Prop extends Stack domain w where
  range : w 11+w 12 < 2^64
  source : Mapped domain (w 12) (w 11)
  apart : w 2 ≤ w 11 ∨ w 11+w 12 ≤ sp w

def byte (w : Registers) (m : RAM) := readLE m 1 (w 11)
def kind (b : Nat) := b%4
def format (b : Nat) := b/4%4
def plainWidth (b : Nat) := if b &&& 4 = 0 then 1 else (format b+3)/2
def codedWidth (b : Nat) := if format b < 2 then 3 else format b+2
def tagMem (w : Registers) (m : RAM) :=
  storeLE (saved w m) 4 (sp w+104) (kind (byte w m))

def tagged (w : Registers) (m : RAM) :=
  header rv (put w 2 (sp w)) (byte w m)

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m a : RAM} {start fuel pc b : Nat}

theorem Input.load (h : Input domain w) (scratch : Scratch w m a)
    (i : Nat) (valid : i < w 12) :
    Mapped domain 1 (w 11 + i) ∧ readLE a 1 (w 11 + i) = readLE m 1 (w 11 + i) := by
  have := h.apart
  refine ⟨fun k lo hi => h.source k (by omega) (by omega), ?_⟩
  exact read_same _ _ (fun k lo hi => scratch.outside h.space k (by omega))

theorem tagMem.scratch (w : Registers) (m : RAM) : Scratch w m (tagMem w m) := by
  apply Scratch.store _ (by omega) (by omega)
  exact fun _ _ => rfl

theorem tagged.fixed (w : Registers) (m : RAM) : Fixed w (tagged w m) := by
  refine ⟨rfl, ?_⟩
  intro i q ne free
  have other : i ≠ 8 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 19 := by
    simp [slots] at free; simp [volatile] at q; omega
  simp only [tagged, header, put, other, ne, ↓reduceIte]

theorem lowKind (b : Nat) : rv.mask b 3 = kind b :=
  Nat.and_two_pow_sub_one_eq_mod b 2

theorem formatEq (b : Nat) : rv.right (rv.left b 60) 62 = format b := by
  change (slli b 60 >>> 62) = _
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, format]
  omega

theorem formatBound (b : Nat) : format b < 4 := Nat.mod_lt _ (by decide)

theorem plainWidth.bounds (b : Nat) : 1 ≤ plainWidth b ∧ plainWidth b ≤ 3 := by
  have := formatBound b
  unfold plainWidth
  split <;> omega

theorem EntryCode.emptyInput (code : EntryCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (link : w 1 = address pc) (fits : w 1 < 2^64) (empty : w 12 = 0) :
    ∃ u, Preserved w u ∧ u 10 = 0 ∧ Link.AtPC text domain s (fuel+3) pc u m := by
  have step := code.gate rv w
  rw [if_pos empty] at step
  have first := hit.then_tail image (by decide) step
  rw [link] at fits
  have leave := code.empty rv w
  rw [link, target_aligned fits (by unfold address origin; omega), dispatch_zero] at leave
  exact ⟨_, Preserved.put_reg _ 10 _ rfl, rfl, first.then_tail image (by decide) leave⟩

theorem EntryCode.classify (code : EntryCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (h : Input domain w) (nonempty : w 12 ≠ 0) :
    Link.AtPC text domain s (fuel+22) (if 1 < kind (byte w m) then start+37 else start+22)
      (tagged w m) (tagMem w m) := by
  have step := code.gate rv w
  rw [if_neg nonempty] at step
  have first := hit.then_tail image (by decide) step
  have := h.top
  have := h.fits 2
  have move : rv.plus (w 2) (2^64-848) = sp w := by
    change (w 2+(2^64-848)) % 2^64 = _
    omega
  have pushed : Link.AtPC text domain s (fuel+15) (start+15) (put w 2 (sp w)) (saved w m) := by
    apply first.then_segment image (k := 14) (by decide)
    rw [code.save, move]
    apply Link.Reaches.save (size := 848) (by omega) inside
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨covered, load⟩ := h.load (m := m) (a := saved w m) (fun _ _ => rfl) 0 (by omega)
  apply pushed.then_segment image (k := 7) (by decide)
  rw [code.tag, show put w 2 (sp w) 11 = w 11 from rfl,
    show rv.plus (w 11) 0 = w 11 from Nat.mod_eq_of_lt (h.fits 11)]
  refine Link.Reaches.load covered (show readLE (saved w m) 1 (w 11) = byte w m from load) ?_
  dsimp only
  rw [show put w 2 (sp w) 2 = sp w from rfl,
    show rv.plus (sp w) 104 = sp w+104 from Nat.mod_eq_of_lt (by omega),
    lowKind, show rv.low (kind (byte w m)) = kind (byte w m) from
      Nat.mod_eq_of_lt (by unfold kind; omega), show rv.plus 0 1 = 1 from rfl]
  apply Link.Reaches.store rfl
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
