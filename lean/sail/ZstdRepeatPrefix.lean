import ZstdInvoke
import ZstdSizeMemory
import ZstdRepeatWire

/-! Compose a canonical direct size prefix and any representable
  literal-only payload. Keep the declared and literal counts distinct
  so the caller can also prove the mismatch branches. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def repeatBody (size : Nat) (f : RunForm) (n : Nat) (b : Byte) : List Byte :=
  sizeField size ++ f.payload n b

structure LiteralEntry (domain : Nat → Prop) (v : Registers) (m : RAM)
    (body : List Byte) : Prop extends DirectEntry domain v where
  source : Source domain v m (sizeField (v 14) ++ body)
  roomBelow : 960 ≤ inner v
  scratch : Mapped domain 960 (inner v-960)
  dataAbove : v 2 ≤ v 11
  outputAbove : v 2 ≤ v 13
  outputFits : v 13+v 14 ≤ 2^64
  buffer : Mapped domain (v 14) (v 13)

structure RepeatEntry (domain : Nat → Prop) (v : Registers) (m : RAM)
    (f : RunForm) (n : Nat) (b : Byte) : Prop extends LiteralEntry domain v m (f.payload n b) where
  fitsCount : n < f.capacity

variable {domain : Nat → Prop} {v : Registers} {m : RAM}
  {f : RunForm} {n : Nat} {b : Byte} {body : List Byte}

theorem RepeatEntry.prefix (h : RepeatEntry domain v m f n b) :
    prefixResult (v 11) (repeatBody (v 14) f n b) =
      if f.width+2 ≤ v 14 then v 14 else 0 := by
  have := f.bounds
  have := h.space
  have := h.dataAbove
  rw [repeatBody, (sizeField.shape h.small).result h.small (by omega)
    (by rw [RunForm.payloadLength]; omega), RunForm.payloadLength]

structure LiteralLayout (v : Registers) (a : RAM) (body : List Byte) : Prop where
  ptr : readLE a 8 (inner v+136) = v 11+(sizeField (v 14)).length
  len : readLE a 8 (inner v+144) = body.length
  dst : readLE (frameRAM v a) 8 (stack v+8) = v 13
  pos : readLE (frameRAM v a) 4 (stack v+16) = 0
  tape : readLE (frameRAM v a) 8 (stack v+24) = 0
  callback : readLE (frameRAM v a) 8 (stack v+168) = 0
  payload : ∀ i x, body[i]? = some x →
    (frameRAM v a (v 11+(sizeField (v 14)).length + i)).toNat = x.toNat

theorem LiteralEntry.layout (h : LiteralEntry domain v m body) (w : Registers)
    (len : body.length ≤ 131072) :
    LiteralLayout v (parsed v w m (sizeField (v 14) ++ body)) body := by
  have := h.top
  have := h.innerTop
  have := h.dataAbove
  have := h.size
  have fits := h.source.fits
  rw [List.length_append] at fits
  let z := parsed v w m (sizeField (v 14) ++ body)
  obtain ⟨ptr, len, tape, keep⟩ := (sizeField.shape h.small).ram (base := v 11)
    (tail := body) h.small (by omega) (by omega) len (by omega)
    (setup v w m) (inner v+136) (stack v+24) (by omega)
  have same (i : Nat) (lo : stack v ≤ i) (away : i < stack v+24 ∨ stack v+32 ≤ i) :
      frameRAM v z i = direct v m i := by
    rw [frameRAM.keep (.inr (by omega))]
    exact (keep i (by omega) away).trans (setup.keep h.toDirectEntry (.inr lo))
  obtain ⟨base, pos, _, zero⟩ := direct.words (m := m) h.toEntry h.small
  change LiteralLayout v z body
  refine ⟨ptr, len, ?_, ?_, ?_, ?_, ?_⟩
  · exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans base
  · exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans pos
  · exact (read_same _ _ (fun i lo hi => frameRAM.keep (.inr (by omega)))).trans tape
  · refine Eq.trans (read_same (other := fun _ => 0) _ _ ?_) rfl
    intro i lo hi
    exact (same i (by omega) (by omega)).trans (zero i (by omega) (by omega))
  intro i x mem
  have atByte : (sizeField (v 14) ++ body)[(sizeField (v 14)).length + i]? = some x := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact mem
  rw [same _ (by omega) (by omega), direct.keep (.inr (by omega)) h.space, Nat.add_assoc]
  exact h.source.bytes _ _ atByte

theorem RepeatEntry.layout (h : RepeatEntry domain v m f n b) (w : Registers) :
    LiteralLayout v (parsed v w m (repeatBody (v 14) f n b)) (f.payload n b) :=
  h.toLiteralEntry.layout w (by rw [RunForm.payloadLength]; have := f.bounds; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
