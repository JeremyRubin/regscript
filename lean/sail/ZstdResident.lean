import ZstdDecodeRun

/-! Build the local Frame and dispatch a resident payload. The compressed
  block receives the updated Input span and the requested output limit. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def recent (v : Registers) (a : RAM) :=
  storeLE (storeLE a 8 (inner v+120) (2^34+1)) 8 (inner v+128) 8

def frameRAM (v : Registers) (a : RAM) :=
  let f := storeLE (storeLE (recent v a) 8 (inner v+96) (v 10)) 8 (inner v+104) 0
  storeLE (storeLE f 4 (inner v+112) 0) 4 (inner v+116) 0

structure BlockCall (v w t : Registers) (a : RAM) (decoder : Nat) : Prop extends LocalRegs v w t where
  link : t 1 = address (decoder+119)
  state : t 10 = inner v+96
  data : t 11 = readLE a 8 (inner v+136)
  len : t 12 = readLE a 8 (inner v+144)
  output : t 13 = stack v+8
  limit : t 14 = v 14

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {a m : RAM}
  {w v t : Registers} {decoder reader block fuel : Nat}

theorem frameRAM.keep {i : Nat} (away : i < inner v+96 ∨ inner v+136 ≤ i) :
    frameRAM v a i = a i := by
  unfold frameRAM recent
  repeat rw [store_outside _ _ _ _ _ (by omega)]

theorem ResidentCode.invoke (code : ResidentCode (loadLinked text 0) decoder block)
    (image : Link.Image text) (h : DirectEntry domain v) (regs : LocalRegs v w t)
    (hit : Link.AtPC text domain s fuel (decoder+30) t a)
    (matchSize : t 10 = v 14) (plain : readLE a 8 (stack v+24) = 0) :
    ∃ u, BlockCall v w u a decoder ∧
      Link.AtPC text domain s (fuel+19) block u (frameRAM v a) := by
  have := h.top
  have := h.innerTop
  have := h.fits 2
  have := h.fits 14
  have add (n : Nat) (small : n ≤ 144) : rv.plus (inner v) n = inner v+n :=
    Nat.mod_eq_of_lt (by omega)
  let len := readLE a 8 (inner v+144)
  let data := readLE a 8 (inner v+136)
  let r := frameRegs rv t 0 len
  have beginFrame : Link.AtPC text domain s (fuel+14) (decoder+114) r (frameRAM v a) := by
    apply hit.then_segment image (k := 14) (by decide)
    rw [code.frame, regs.tape, show rv.plus (stack v+24) 0 = stack v+24 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) plain ?_
    rw [regs.sp, add 120 (by decide), add 128 (by decide), add 144 (by decide)]
    have load : readLE (recent v a) 8 (inner v+144) = len := by
      apply read_same
      intro i lo hi
      rw [recent, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    refine Link.Reaches.store rfl (Link.Reaches.store rfl
      (Link.Reaches.load (fun i lo hi => h.localStack i (by omega) (by omega)) load ?_))
    dsimp only
    rw [regs.work, add 96 (by decide), add 104 (by decide), add 112 (by decide),
      add 116 (by decide), if_pos rfl]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl
      (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))))
  have ready : Link.AtPC text domain s (fuel+17) (decoder+117) (blockRegs rv r data)
      (frameRAM v a) := by
    apply beginFrame.then_segment image (k := 3) (by decide)
    rw [code.prepare, show r 2 = inner v from regs.sp, add 136 (by decide)]
    have load : readLE (frameRAM v a) 8 (inner v+136) = data :=
      read_same _ _ (fun i lo hi => frameRAM.keep (.inr lo))
    exact Link.Reaches.load (fun i lo hi => h.localStack i (by omega) (by omega)) load
      (Link.Reaches.tail _ _ _ _)
  let u := put (blockRegs rv r data) 1 (address (decoder+119))
  refine ⟨u, ⟨⟨regs.sp, regs.out, regs.tape, regs.work, ?_⟩, rfl, ?_, rfl, rfl, ?_, ?_⟩,
    ready.then_tail image (by decide) (Replay.direct_call code.call _)⟩
  · intro i quiet ne free
    have other : i ≠ 1 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 := by
      simp [decodeSlots] at free; simp [volatile] at quiet; omega
    simp only [u, blockRegs, r, frameRegs, put, other, ↓reduceIte]
    exact regs.fixed i quiet ne free
  · change rv.plus (t 2) 96 = _
    rw [regs.sp, add 96 (by decide)]
  · change rv.plus (t 8) 0 = _
    rw [regs.out]
    exact Nat.mod_eq_of_lt (by omega)
  change rv.plus (t 10) 0 = _
  rw [matchSize]
  exact Nat.mod_eq_of_lt (h.fits 14)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
