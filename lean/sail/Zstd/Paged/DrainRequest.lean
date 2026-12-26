import Zstd.Paged.DrainEffect
import Zstd.Paged.RouteMemory

/-! The common paged literal call may serve a partial request before
    a match or consume the complete suffix at the end of a block. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Drain

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}

structure Request (domain : Nat → Prop) (o : Output) (w : Registers) (m initial : RAM)
    (work lo hi : Nat) (p : Pending) (old : Zstd.Bytes) (pc : Nat) : Prop where
  area : Area domain o (w 2) (w 10) work lo hi
  stored : p.Stored domain (w 2) (w 10) work lo hi m
  hist : o.History m initial (Zstd.memory old) old.size
  fits : w 13 ≤ p.count
  size : old.size+w 13 ≤ o.size
  regs : ∀ i, w i < 2^64
  link : w 1 = address pc
  ptr : w 11 = o.ptr
  desc : w 12 = w 2+96

def Returned (domain : Nat → Prop) (o : Output) (w : Registers) (m initial : RAM)
    (work lo hi : Nat) (p : Pending) (old : Zstd.Bytes) (pc : Nat)
    (back : Cpu) (ds : List Delivery) :=
  ∃ k t a, Preserved w t ∧ Link.AtPC text domain back k pc t a ∧ Literal.Outside w o m a ∧
    match p.take (w 13) with
    | none => t 10 = 0
    | some (b,q) =>
      let made := old ++ b.data
      t 10 = 1 ∧ made.size = old.size+w 13 ∧
      o.History a initial (Zstd.memory made) made.size ∧
      o.stream (Zstd.memory old) old.size ++ ds = o.stream (Zstd.memory made) made.size ∧
      q.Stored domain (w 2) (w 10) work lo hi a

theorem Request.space (h : Request domain o w m initial work lo hi p old pc) :
    Literal.CodedSpace domain w o work lo hi :=
  h.area.literal rfl rfl h.ptr h.desc h.regs

theorem Request.tape (h : Request domain o w m initial work lo hi p old pc) : w 2 ≤ o.start := by
  have := h.area.state
  have := h.area.record
  have := h.area.tape
  omega

theorem Request.plain (h : Request domain o w m initial work lo hi (.plain tag src data) old pc) :
    Literal.Plain domain w o tag (data.size-w 13) old.size (w 13) src m
      (Zstd.memory (old ++ (data.extract 0 (w 13)).data)) := by
  have raw : Pending.Plain (w 2) lo hi tag src m data := h.stored
  have fits : w 13 ≤ data.size := h.fits
  have eq : w 13 + (data.size-w 13) = data.size := by omega
  have := raw.start
  have := raw.stop
  have := h.area.input
  have := h.area.state
  have := h.area.record
  have := h.area.buffer
  have := h.area.srcBuffer
  have := h.area.endPtr
  have := h.desc
  refine ⟨by rw [h.desc]; exact h.area.desc,by rw [h.desc]; exact raw.pointer,
    by rw [h.desc]; exact raw.kind,by rw [h.desc,eq]; exact raw.count,raw.plain,
    by rw [eq]; exact raw.small,by omega,by rw [eq]; omega,?_,by rw [eq]; omega,
    by rw [eq]; omega,by rw [eq]; omega,?_⟩
  · rw [eq]
    exact fun i l b => h.area.mapped i (by omega) (by omega)
  intro i lt
  have e : i < (data.extract 0 (w 13)).size := by simp; omega
  rw [Zstd.memory,Array.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    Array.getElem?_eq_getElem (xs := (data.extract 0 (w 13)).data) e,raw.bytes i (by omega)]
  change _ = (data.extract 0 (w 13))[i]
  simp only [ByteArray.getElem_extract,Nat.zero_add]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Drain
