import ZstdEmitEntry
import ZstdEmitVerifier
import Zstd.Huffman.EmitAdvancePartState

/-! The emitter saves thirteen registers. Only the stack pointer and
    unspilled registers must survive all visits to the inner loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {u v t w : Registers} {m a : RAM} {s : Cpu}
  {base kind pos available fuel pc : Nat}

structure CallStack (domain : Nat → Prop) (w : Registers) : Prop where
  fits : ∀ i, w i < 2^64
  space : 112 ≤ w 2
  stack : Mapped domain 112 (sp w)

theorem CallStack.top (h : CallStack domain w) : sp w+112 = w 2 :=
  Nat.sub_add_cancel h.space

theorem CallStack.keep (h : CallStack domain w) (m : RAM) (i : Nat) (hi : w 2 ≤ i) :
    saved w m i = m i := by
  have := h.top
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

structure Protected (w t : Registers) : Prop where
  stack : t 2 = sp w
  kept : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → t i = w i

theorem Protected.part (h : Protected w u) (same : PartKept u v) : Protected w v := by
  refine ⟨(same 2 (by decide)).trans h.stack,?_⟩
  intro i quiet ne free
  refine (same i ?_).trans (h.kept i quiet ne free)
  simp [slots] at free
  simp [volatile] at quiet
  simp
  omega

structure CodedResident (domain : Nat → Prop) (w : Registers) (m : RAM)
    (base kind pos available : Nat) : Prop extends CallStack domain w where
  output : Mapped domain 24 (w 11)
  literals : Descriptor domain (w 12)
  bounds : w 11+24 ≤ 2^64
  separate : w 2 ≤ w 11 ∧ w 2 ≤ w 12 ∧ (w 11+24 ≤ w 12 ∨ w 12+92 ≤ w 11)
  positive : 0 < w 13
  size : w 13+pos ≤ 131072
  coded : kind = 2 ∨ kind = 3
  tape : readLE m 8 (w 11+16) = 0
  baseAt : readLE m 8 (w 11) = base
  posAt : readLE m 4 (w 11+8) = pos
  mode : readLE m 4 (w 12+8) = kind
  avail : readLE m 4 (w 12+88) = available
  small : available < 2^31
  fitsDst : base+pos < 2^64

structure Entered (w t : Registers) (base pos available : Nat) : Prop extends Protected w t where
  frame : t 18 = w 10
  lit : t 9 = w 12
  dst : t 10 = base+pos
  count : t 8 = w 13
  avail : t 17 = available
  limit : t 11 = 63
  bits : t 12 = 64
  offset : t 13 = 4096
  step : t 14 = 8

theorem CodedResident.outside (h : CodedResident domain w m base kind pos available)
    (i : Nat) (hi : w 2 ≤ i) (away : i < w 11+8 ∨ w 11+12 ≤ i) :
    advancedAt w m pos i = m i := by
  rw [advancedAt,store_outside _ _ _ _ _ away,h.toCallStack.keep m i hi]

theorem CodedResident.spills (h : CodedResident domain w m base kind pos available)
    (i : Nat) (hi : i < w 2) : advancedAt w m pos i = saved w m i := by
  have := h.separate
  exact store_outside _ _ _ _ _ (by omega)

theorem CodedResident.position (h : CodedResident domain w m base kind pos available) :
    readLE (advancedAt w m pos) 4 (w 11+8) = pos+w 13 := by
  have := h.size
  rw [Nat.add_comm pos]
  exact read_store (saved w m) 4 (w 11+8) (w 13+pos) (by omega)

theorem CallStack.save (hit : Link.AtPC Verifier.text domain s fuel ZstdPC.emit w m)
    (h : CallStack domain w) :
    Link.AtPC Verifier.text domain s (fuel+16) (if w 13 = 0 then ZstdPC.emit+360 else ZstdPC.emit+16)
      (put (put w 2 (sp w)) 20 1) (saved w m) := by
  have := h.top
  have := h.fits 2
  have move : rv.plus (w 2) (2^64-112) = sp w := by
    change (w 2+(2^64-112)) % 2^64 = _
    omega
  have code : EntryCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_entry
  apply hit.then_segment verifier_image (by decide)
  rw [code.enter,move]
  dsimp only
  apply Link.Reaches.save (size := 112) (by omega) inside
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
