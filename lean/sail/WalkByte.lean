import WalkCommon

/-! The byte calls in rs_walk_step write into the low 56 bytes of the
  stack frame. The seven spills must survive even when a callee returns EOF. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start fuel pos next reader : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}

/-- The restore sequence recovers the original values of all spilled
registers, so a handler can use them for its own locals. -/
theorem Frame.write (frame : Frame domain v pc w m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Frame domain v pc (put w i x) m := by
  have sp : put w i x 2 = w 2 := if_neg (by rintro rfl; revert ok; decide)
  refine ⟨by rw [sp, frame.top], frame.room, frame.link, ?_, by rw [sp]; exact frame.mapped, ?_⟩
  · intro j quiet other free
    rw [put, if_neg (by rintro rfl; simp [quiet, free] at ok)]
    exact frame.fixed j quiet other free
  rw [sp]
  exact frame.saved

theorem Frame.sp (frame : Frame domain v pc w m) : w 2 = base v := by
  have := frame.top
  unfold base
  omega

def localByte (v : Registers) (len pos : Nat) (bs : List UInt8) (m : RAM) :=
  operandByteRAM (v 12) (base v+pos) len bs m

theorem localByte.outside (i : Nat) (away : i ≠ base v+pos)
    (cursor : i < v 12+16 ∨ v 12+24 ≤ i) :
    localByte v len pos bs m i = m i := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    dsimp only [localByte, operandByteRAM, OperandReader.advance]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]

theorem localByte.value :
    readLE (localByte v len pos (b::bs) m) 1 (base v+pos) = b.toNat :=
  read_store _ _ _ _ b.toNat_lt

theorem Caller.afterByte (h : Caller domain v pc p len) (low : pos < 56)
    (input : OperandReader (v 12) p len m bs) :
    OperandReader (v 12) p len (localByte v len pos bs m) bs.tail := by
  have := h.top
  have := h.reader
  have := h.room
  have := h.bytes
  cases bs with
  | nil => exact input
  | cons b bs => exact input.byte _ (by omega) (by omega)

theorem Frame.byte (frame : Frame domain v pc w m)
    (leaf : Link.Leaf text reader rsByteBytes)
    (call : Link.AtPC text domain s fuel reader w m)
    (link : w 1 = address next) (rd : w 10 = v 12) (dst : w 11 = base v+pos)
    (low : pos < 56) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m bs) :
    let a := localByte v len pos bs m
    ∃ u, Preserved w u ∧ Frame domain v pc u a ∧
      u 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC text domain s (fuel+12) next u a ∧ OperandReader (v 12) p len a bs.tail := by
  obtain ⟨_, steps, entry, memory⟩ := call
  have := h.top
  have := h.room
  have := h.fits 2
  have := h.reader
  have align := frame.sp
  have hdr : Mapped domain 24 (w 10) := rd.symm ▸ h.header
  have r : OperandReader (w 10) p len m bs := rd.symm ▸ input
  obtain ⟨u, keep, status, done, more, ready⟩ := verifier_byte leaf entry memory link hdr
    (fun _ => h.program) r (by omega)
  rw [rd, dst] at ready
  refine ⟨u, keep, frame.keep (fun i _ q => keep i q) ?_, status,
    ⟨done, steps.append more, ready⟩, h.afterByte low input⟩
  intro i lo hi
  exact localByte.outside i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
