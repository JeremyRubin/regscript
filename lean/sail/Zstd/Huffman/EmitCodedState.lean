import Zstd.Huffman.QueueMemory
import Zstd.Huffman.EmitAdvanceEntry
import Zstd.Huffman.EmitAdvanceReturn

/-! Resident coded output is contiguous. The descriptor, stack and
    output position remain separate from the bytes read or emitted. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {idx width work lo hi base pos fuel pc : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {old out : ByteArray}

structure CodedSite (domain : Nat → Prop) (w : Registers) (m : RAM)
    (work lo hi base pos : Nat) : Prop extends CallStack domain w where
  output : Mapped domain 24 (w 11)
  bounds : w 11+24 ≤ 2^64
  separate : w 2 ≤ w 11 ∧ w 2 ≤ w 12 ∧ (w 11+24 ≤ w 12 ∨ w 12+92 ≤ w 11)
  size : w 13+pos ≤ 131072
  tape : readLE m 8 (w 11+16) = 0
  baseAt : readLE m 8 (w 11) = base
  posAt : readLE m 4 (w 11+8) = pos
  targets : Targets domain (w 12) (w 10) work lo hi (base+pos) (w 13)
  frameAway : w 11+12 ≤ w 10 ∨ w 10+12 ≤ w 11+8
  workAway : w 11+12 ≤ work+5120 ∨ work+9216 ≤ w 11+8
  inputAway : w 11+12 ≤ lo ∨ hi ≤ w 11+8
  outputAway : w 11+12 ≤ base+pos ∨ base+pos+w 13 ≤ w 11+8

structure CodedStable (w : Registers) (m a : RAM) (base pos : Nat) : Prop where
  position : readLE a 4 (w 11+8) = pos+w 13
  outside : ∀ i, (i < sp w ∨ w 2 ≤ i) → (i < w 11+8 ∨ w 11+12 ≤ i) →
    (i < w 12+12 ∨ w 12+92 ≤ i) → (i < base+pos ∨ base+pos+w 13 ≤ i) → a i = m i

def CodedResult (domain : Nat → Prop) (s : Cpu) (w : Registers) (m : RAM)
    (pc work lo hi base pos : Nat) (tree : Zstd.Huffman) (width : Nat) (old : ByteArray)
    (result : Option (ByteArray × List Segment)) : Prop :=
  ∃ k v a, Preserved w v ∧ CodedStable w m a base pos ∧
    Link.AtPC Verifier.text domain s k pc v a ∧
    match result with
    | none => v 10 = 0
    | some (out,rest) => v 10 = 1 ∧ Appended old out a (base+pos) (w 13) ∧
        ∃ j, Queue domain a (w 12) (w 10) work lo hi tree j width rest

theorem CodedSite.resident (h : CodedSite domain w m work lo hi base pos)
    (q : Queue domain m (w 12) (w 10) work lo hi tree idx width ss)
    (live : 0 < w 13) : CodedResident domain w m base (readLE m 4 (w 12+8)) pos (quota ss) := by
  have := h.targets.fits
  exact ⟨h.toCallStack,h.output,q.desc,h.bounds,h.separate,live,h.size,q.kind,h.tape,
    h.baseAt,h.posAt,rfl,q.avail,Nat.lt_of_le_of_lt (quota_le ss) q.bound,by omega⟩

theorem CallStack.outside (h : CallStack domain w) (m : RAM) (i : Nat)
    (away : i < sp w ∨ w 2 ≤ i) : saved w m i = m i := by
  have := h.top
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

theorem CodedSite.advanced (h : CodedSite domain w m work lo hi base pos)
    (q : Queue domain m (w 12) (w 10) work lo hi tree idx width ss) (live : 0 < w 13) :
    Queue domain (advancedAt w m pos) (w 12) (w 10) work lo hi tree idx width ss := by
  have := h.separate
  have := h.frameAway
  have := h.workAway
  have := h.inputAway
  have := q.stack
  have := q.workspace
  have := q.buffer
  apply q.same
  all_goals intro i low high; exact (h.resident q live).outside i (by omega) (by omega)

theorem CodedSite.emptyQueue (h : CodedSite domain w m work lo hi base pos)
    (q : Queue domain m (w 12) (w 10) work lo hi tree idx width ss) :
    Queue domain (saved w m) (w 12) (w 10) work lo hi tree idx width ss := by
  have := h.separate
  have := q.stack
  have := q.workspace
  have := q.buffer
  apply q.same
  all_goals intro i low high; exact h.toCallStack.keep m i (by omega)

theorem CodedSite.emptyStable (h : CodedSite domain w m work lo hi base pos)
    (zero : w 13 = 0) : CodedStable w m (saved w m) base pos := by
  have := h.separate
  refine ⟨?_,fun i stack _ _ _ => h.toCallStack.outside m i stack⟩
  rw [zero,Nat.add_zero]
  exact (read_same _ _ fun i lo hi => h.toCallStack.keep m i (by omega)).trans h.posAt

theorem CodedSite.stable (h : CodedSite domain w m work lo hi base pos)
    (res : CodedResident domain w m base (readLE m 4 (w 12+8)) pos (quota ss))
    (same : Untouched (w 12) (base+pos) (w 13) (advancedAt w m pos) a) :
    CodedStable w m a base pos ∧
    ∀ i, sp w+8 ≤ i → i < w 2 → a i = saved w m i := by
  have := h.separate
  have := h.outputAway
  have := h.targets.stack
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (read_same _ _ fun i lo hi => same i (by omega) (by omega)).trans res.position
  · intro i stack slot lit dst
    rw [same i lit dst,advancedAt,store_outside _ _ _ _ _ slot]
    exact h.toCallStack.outside m i stack
  intro i _ hi
  exact (same i (by omega) (by omega)).trans (res.spills i hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
