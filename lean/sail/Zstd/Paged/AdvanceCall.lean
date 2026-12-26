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

def callback (o : Output) (v : Registers) (pos pc : Nat) :=
  put (pageRegs rv v (o.page (pos/2048)) o.arg) 1 (address pc)

theorem Sending.args (h : Fragment domain o m pos n) (r : Sending o w v out pos n)
    (pc : Nat) :
    let t := callback o v pos pc
    t 11 = pos/2048*2048 ∧ t 12 = o.page (pos/2048) ∧ t 13 = pos%2048+n ∧ Restores w t := by
  have := h.size
  have := h.layout.limit
  have first := RVPagedMatch.start_mask (pos := pos) (by omega)
  have diff : rv.subWord (pos+n) (pos/2048*2048) = pos%2048+n := by
    rw [Block.wordDifference (by omega) h.small]
    omega
  refine ⟨?_,rfl,?_,?_⟩
  · simp [callback,pageRegs,put,r.old,first]
    exact RVPagedMatch.extend_word (n := pos/2048*2048) (by omega)
  · simp [callback,pageRegs,put,r.old,r.stop,first,diff]
    exact RVPagedMatch.extend_word (n := pos%2048+n) (by omega)
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 15 := by
    simp [volatile] at quiet
    omega
  simp [callback,pageRegs,put,ne,free,r.keep i quiet]

theorem Sending.snapshot_eq (h : Fragment domain o m pos n) (r : Sending o w v out pos n)
    (pc : Nat) :
    snapshot (o.after m pos n) (callback o v pos pc) = delivered o m pos n := by
  obtain ⟨start,page,count,_⟩ := r.args h pc
  unfold snapshot delivered
  rw [start,page,count]
  congr 1
  exact List.map_congr_left fun i hi => h.bytes i (List.mem_range.mp hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
