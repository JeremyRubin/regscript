import Zstd.Paged.LiteralCodedRun
import Zstd.Paged.LiteralPlainRun
import Zstd.Paged.PendingMemory
import Zstd.Paged.ReplayCall

/-! Memory shared by both sequence copy paths. The output record is
    between the block's own stack frame and the external buffers. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}

structure Area (domain : Nat → Prop) (o : Output) (sp frame work lo hi : Nat) : Prop where
  layout : o.Layout domain
  paged : o.start ≠ 0
  visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc
  room : 112 ≤ sp
  nested : Mapped domain 112 (sp-112)
  stack : Mapped domain 848 sp
  state : sp+848 ≤ frame
  record : frame+37 ≤ o.ptr
  input : o.ptr+184 ≤ lo
  workspace : o.ptr+184 ≤ work
  buffer : o.ptr+184 ≤ o.base
  tape : o.ptr+184 ≤ o.start
  last : o.last ≠ 0 → o.ptr+184 ≤ o.last
  top : o.base+131072 < 2^64
  endPtr : hi < 2^64
  mapped : Mapped domain (hi-lo) lo
  srcBuffer : hi ≤ o.base ∨ o.base+131072 ≤ lo
  workBuffer : work+9216 ≤ o.base ∨ o.base+131072 ≤ work
  srcLast : o.last ≠ 0 → hi ≤ o.last ∨ o.last+o.lastBytes ≤ lo
  workLast : o.last ≠ 0 → work+9216 ≤ o.last ∨ o.last+o.lastBytes ≤ work

theorem Area.desc (h : Area domain o sp frame work lo hi) :
    Emit.Descriptor domain (sp+96) := by
  have := h.layout.recordTop
  have := h.state
  have := h.record
  exact ⟨by omega, fun i l b => h.stack i (by omega) (by omega)⟩

theorem Area.targets (h : Area domain o sp frame work lo hi) :
    Emit.Targets domain (sp+96) frame work lo hi o.base 131072 := by
  have := h.state
  have := h.record
  have := h.buffer
  have := h.workBuffer
  exact ⟨⟨h.top,h.layout.buffer,by omega,by omega⟩,by omega,h.srcBuffer⟩

theorem Area.literal (h : Area domain o sp frame work lo hi)
    (stack : w 2 = sp) (state : w 10 = frame) (ptr : w 11 = o.ptr)
    (desc : w 12 = sp+96) (fits : ∀ i, w i < 2^64) :
    Literal.CodedSpace domain w o work lo hi := by
  have := h.state
  have := h.record
  have := h.buffer
  have := h.input
  have := h.tape
  have := h.workspace
  refine ⟨⟨⟨fits,stack.symm ▸ h.room,?_⟩,h.layout,ptr,h.paged,h.visit,by omega,by omega,
    by omega,by omega,by omega,by omega⟩,?_,by omega,by omega,by omega⟩
  · unfold Emit.sp
    rw [stack]
    exact h.nested
  rw [desc,state]
  exact h.targets

theorem Area.matchCall (h : Area domain o sp frame work lo hi)
    (stack : w 2 = sp) (ptr : w 10 = o.ptr) (fits : ∀ i, w i < 2^64) :
    Match.Region domain w o := by
  have := h.state
  have := h.record
  have := h.buffer
  have := h.tape
  refine ⟨⟨stack.symm ▸ h.room,?_,fits⟩,h.layout,ptr,h.visit,by omega,by omega,by omega,?_⟩
  · unfold Match.sp
    rw [stack]
    exact h.nested
  intro enabled
  have := h.last enabled
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
