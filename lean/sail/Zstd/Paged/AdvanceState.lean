import Zstd.Paged.AdvanceCode

/-! Treat the common page boundary and final partial page as a
    single delivery when they coincide. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

def Output.after (o : Output) (m : RAM) (pos n : Nat) :=
  storeLE m 4 (o.ptr+8) (pos+n)

def due (size stop : Nat) : Prop := stop%2048 = 0 ∨ stop = size

def delivered (o : Output) (m : RAM) (pos n : Nat) : Delivery :=
  let start := pos / 2048 * 2048
  ⟨start,(List.range (pos%2048+n)).map fun i => m (o.page (pos/2048) + i)⟩

open Classical in
def deliveries (o : Output) (m : RAM) (pos n : Nat) : List Delivery :=
  if o.visit ≠ 0 ∧ due o.size (pos+n) then [delivered o m pos n] else []

structure Fragment (domain : Nat → Prop) (o : Output) (m : RAM) (pos n : Nat) : Prop where
  layout : o.Layout domain
  stored : o.Stored m
  position : readLE m 4 (o.ptr+8) = pos
  pointer : readLE m 8 (o.ptr+152) = o.page (pos/2048)
  live : 0 < n
  size : pos+n ≤ o.size
  room : pos%2048+n ≤ 2048
  visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc

theorem Fragment.small (h : Fragment domain o m pos n) : pos+n < 2^31 :=
  by have := h.layout.limit; have := h.size; omega

theorem Fragment.endPtr (h : Fragment domain o m pos n) :
    o.page (pos/2048)+(pos%2048+n) ≤ 2^64 := by
  have := h.layout.bufferTop
  have := h.room
  have := o.slot_lt (pos/2048)
  unfold Output.page
  omega

theorem Fragment.mapped (h : Fragment domain o m pos n) :
    Mapped domain (pos%2048+n) (o.page (pos/2048)) := by
  have := h.room
  have := o.slot_lt (pos/2048)
  unfold Output.page
  exact fun i lo hi => h.layout.buffer i (by omega) (by omega)

theorem Fragment.read (h : Fragment domain o m pos n) (k len : Nat)
    (positive : 0 < len) (before : 12 ≤ k) (inside : k+len ≤ 184) :
    Mapped domain len (o.ptr+k) ∧ rv.plus o.ptr k = o.ptr+k ∧
    readLE (o.after m pos n) len (o.ptr+k) = readLE m len (o.ptr+k) := by
  have := h.layout.recordTop
  refine ⟨fun i lo hi => h.layout.record i (by omega) (by omega),?_,?_⟩
  · exact Nat.mod_eq_of_lt (by omega)
  exact read_same _ _ fun i lo hi => store_outside _ _ _ _ _ (by omega)

theorem Fragment.bytes (h : Fragment domain o m pos n) (i : Nat) (live : i < pos%2048+n) :
    o.after m pos n (o.page (pos/2048) + i) = m (o.page (pos/2048) + i) := by
  have := h.layout.recordBuffer
  have := h.room
  have := o.slot_lt (pos/2048)
  unfold Output.page
  exact store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
