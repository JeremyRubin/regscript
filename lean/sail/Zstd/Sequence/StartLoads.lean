import Zstd.Sequence.StartCode
import Zstd.Sequence.StartState

/-! Show when the three inputs to start_bits are read. The have_sequences
    flag is set even when the remaining bitstream is empty. Only a nonempty
    bitstream causes the base pointer and final byte to be read. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def sizeRegs (u t : Registers) (m : RAM) := put (put t 15 (startSize u m)) 11 1

def markerRegs (u t : Registers) (m : RAM) :=
  lastRegs rv (sizeRegs u t m) (startBase u m) (startByte u m)

def widthRegs (u t : Registers) (m : RAM) :=
  logRegs rv (markerRegs u t m) (readLE m 4 (u 10+12)) (readLE m 4 (u 10+16))
    (readLE m 4 (u 10+20))

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u t : Registers}
  {m : RAM} {fuel start : Nat}

private theorem StartInput.fromStack (h : StartInput domain u t m) {n : Nat}
    (bound : n < 848) : rv.plus (t 2) n = sp u+n := by
  have := h.top
  have := h.fits 2
  rw [h.stack]
  exact Nat.mod_eq_of_lt (by omega)

private theorem StartInput.fromFrame (h : StartInput domain u t m) {n : Nat}
    (bound : n < 37) : rv.plus (t 18) n = u 10+n := by
  have := h.data
  have := h.range
  rw [h.frame]
  exact Nat.mod_eq_of_lt (by omega)

theorem StartCode.mark (code : StartCode (loadLinked text 0) start) (image : Link.Image text)
    (h : StartInput domain u t m) (hit : Link.AtPC text domain s fuel (start+189) t m) :
    Link.AtPC text domain s (fuel+4) (if startSize u m = 0 then start+502 else start+193)
      (sizeRegs u t m) (startFlag u m) := by
  have mapped : Mapped domain 8 (sp u+200) := fun i lo hi => h.mapped i (by omega) (by omega)
  apply hit.then_segment image (by decide)
  rw [code.size, h.fromStack (n := 200) (by decide)]
  refine Link.Reaches.load mapped (show readLE m 8 (sp u+200) = startSize u m from rfl) ?_
  dsimp only
  rw [h.fromFrame (n := 36) (by decide)]
  apply Link.Reaches.store (show rv.byte (rv.plus 0 1) = 1 from rfl)
  split <;> exact Link.Reaches.tail _ _ _ _

theorem StartInput.decrement (h : StartInput domain u t m) (live : startSize u m ≠ 0) :
    rv.plus (startSize u m) (2^64-1) = startSize u m-1 := by
  have := h.size
  change (startSize u m + (2^64-1)) % 2^64 = _
  omega

theorem StartCode.marker (code : StartCode (loadLinked text 0) start) (image : Link.Image text)
    (h : StartInput domain u t m) (live : startSize u m ≠ 0)
    (hit : Link.AtPC text domain s fuel (start+193) (sizeRegs u t m) (startFlag u m)) :
    Link.AtPC text domain s (fuel+8) (if startByte u m = 0 then start+502 else start+201)
      (markerRegs u t m) (startRAM u t m) := by
  have mapped : Mapped domain 8 (sp u+192) := fun i lo hi => h.mapped i (by omega) (by omega)
  have last : rv.plus (rv.plus (startBase u m) (rv.plus (startSize u m) (2^64-1))) 0 =
      startBase u m + (startSize u m-1) := by
    have := h.range
    rw [h.decrement live]
    change ((startBase u m + (startSize u m-1)) % 2^64 + 0) % 2^64 = _
    omega
  obtain ⟨src,value⟩ := h.byteRead live
  rw [startRAM,if_neg live] at value ⊢
  apply hit.then_segment image (by decide)
  rw [code.last, show sizeRegs u t m 2 = t 2 from rfl, h.fromStack (n := 48) (by decide),
    h.fromStack (n := 56) (by decide), h.fromStack (n := 192) (by decide)]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.load mapped h.cursor ?_))
  rw [h.fromStack (n := 88) (by decide), show sizeRegs u t m 15 = startSize u m from rfl, last]
  refine Link.Reaches.store rfl (Link.Reaches.load src value ?_)
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

theorem StartCode.width (code : StartCode (loadLinked text 0) start) (image : Link.Image text)
    (h : StartInput domain u t m)
    (hit : Link.AtPC text domain s fuel (start+201) (markerRegs u t m) (startRAM u t m)) :
    Link.AtPC text domain s (fuel+8) (if startByte u m ≠ 1 then start+795 else start+209)
      (widthRegs u t m) (startRAM u t m) := by
  obtain ⟨ll,readLL⟩ := h.headerRead (n := 12) (by decide)
  obtain ⟨off,readOff⟩ := h.headerRead (n := 16) (by decide)
  obtain ⟨ml,readML⟩ := h.headerRead (n := 20) (by decide)
  apply hit.then_segment image (by decide)
  rw [code.logs, show markerRegs u t m 18 = t 18 from rfl, h.fromFrame (n := 12) (by decide)]
  refine Link.Reaches.load ll readLL ?_
  rw [h.fromFrame (n := 16) (by decide)]
  refine Link.Reaches.load off readOff ?_
  rw [h.fromFrame (n := 20) (by decide)]
  refine Link.Reaches.load ml readML ?_
  dsimp only
  rw [show markerRegs u t m 14 = startByte u m from rfl, show rv.plus 0 1 = 1 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
