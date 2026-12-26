import Zstd.Paged.AdvanceState
import Zstd.Paged.Resume
import Zstd.Sequence.StatesBits
import RegScript.RV.Match.Page

/-! The linked callback sees the bytes of this page, including the
    prefix written by earlier fragments in the same slot. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {v w u : Registers} {m a : RAM}
  {pos n start send out len target fuel : Nat} {s : Cpu}

def Advanced (domain : Nat → Prop) (o : Output) (w : Registers) (m : RAM)
    (pos n pc : Nat) (back : Cpu) (events : List Delivery) :=
  events = deliveries o m pos n ∧ ∃ v, Restores w v ∧ Resume domain back pc v (o.after m pos n)

structure Sending (o : Output) (w v : Registers) (out pos n : Nat) : Prop where
  keep : Preserved w v
  ptr : v out = o.ptr
  old : v 10 = pos
  stop : v 11 = pos+n
  visitor : v 14 = o.visit

def pageStart (pos : Nat) := rv.mask pos (2^64-2048)
def widen (x : Nat) := rv.right (rv.left x 32) 32

structure Notice (o : Output) (w t : Registers) (pos n pc : Nat) : Prop where
  link : t 1 = address pc
  context : t 10 = o.arg
  offset : t 11 = widen (pageStart pos)
  page : t 12 = o.page (pos/2048)
  length : t 13 = widen (rv.subWord (pos+n) (pageStart pos))
  keep : Restores w t

variable {t : Registers} {pc : Nat}

theorem Notice.values (h : Fragment domain o m pos n) (r : Notice o w t pos n pc) :
    t 11 = pos/2048*2048 ∧ t 13 = pos%2048+n := by
  have := h.size
  have := h.layout.limit
  have first : pageStart pos = pos/2048*2048 := RVPagedMatch.start_mask (by omega)
  have diff : rv.subWord (pos+n) (pos/2048*2048) = pos%2048+n := by
    rw [Block.wordDifference (by omega) h.small]
    omega
  rw [r.offset,r.length,first,diff]
  exact ⟨RVPagedMatch.extend_word (by omega),RVPagedMatch.extend_word (by omega)⟩

theorem Notice.snapshot_eq (h : Fragment domain o m pos n) (r : Notice o w t pos n pc) :
    snapshot (o.after m pos n) t = delivered o m pos n := by
  obtain ⟨start,count⟩ := r.values h
  unfold snapshot delivered
  rw [start,r.page,count]
  congr 1
  exact List.map_congr_left fun i hi => h.bytes i (List.mem_range.mp hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
