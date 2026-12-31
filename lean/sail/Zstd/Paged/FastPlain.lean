import Zstd.Paged.FastStart

/-! The inline plain copy consumes only its requested prefix. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Fast

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open FourHNative (nativeSchedule)
open ZstdMatch (pagePieces copyPieces)

variable {domain : Nat → Prop} {o : Output} {m a z initial bytes : RAM} {s : Cpu}
  {w v u : Registers} {pos lit len dist stack fuel : Nat} {input output : Zstd.Bytes}
variable {work lo hi src tag : Nat} {p rest : Pending} {data buf : ByteArray}

def Spill (sp dst n : Nat) (m a : RAM) :=
  ∀ i, (i < sp+8 ∨ sp+16 ≤ i) → (i < sp+24 ∨ sp+40 ≤ i) →
    (i < sp+96 ∨ sp+188 ≤ i) → (i < dst ∨ dst+n ≤ i) → a i = m i

def LiteralResult (domain : Nat → Prop) (w : Registers) (m : RAM)
    (work lo hi dst lit : Nat) (p : Pending) (s : Cpu) :=
  ∃ k t a, Block.CopyMatch.Held w t ∧ t 23 = w 23 ∧ Spill (w 2) dst lit m a ∧
    readLE a 8 (w 2+32) = lit * 2^32 ∧
    match p.take lit with
    | none => Link.AtPC text domain s k (ZstdPC.block+502) t a
    | some (b,q) => t 12 = dst ∧ Emit.Appended .empty b a dst lit ∧
        q.Stored domain (w 2) (w 18) work lo hi a ∧
        Link.AtPC text domain s k (ZstdPC.block+1368) t a

theorem Start.plain (h : Start domain o w m initial work lo hi lit len dist
    (.plain tag src data) input) (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) w m) :
    Link.ThroughMemory text domain (LiteralResult domain w m work lo hi (o.address input.size)
      lit (.plain tag src data)) s := by
  have raw := h.raw
  have a : Pending.Plain (w 2) lo hi tag src m data := h.stored
  have fits : lit ≤ data.size := h.fits
  have count : w 24 = data.size := h.available
  have := h.area.input
  have := h.area.srcBuffer
  have := h.area.record
  have := h.area.buffer
  have := h.area.state
  have lower : o.base ≤ o.page (input.size/2048) := Nat.le_add_right _ _
  have range := h.span.range
  unfold Output.address at range
  apply (raw.run hit).map
  rintro back ⟨k,t,kept,dst,go⟩
  refine ⟨k,t,_,fun i ne quiet free => kept i ne (by simp at free; omega) quiet,
    kept 23 (by decide) (by decide) rfl,?_,raw.high,dst,?_,?_,go⟩
  · exact fun i first second desc out => raw.outside i first second (by omega) (by omega) out
  · refine ⟨by simp [Nat.min_eq_left fits],by simp,?_⟩
    intro i small
    have read := raw.read i small
    rw [show (if tag = 0 then i else 0) = Literal.sourceStep tag i from rfl,
      a.bytes i (by omega)] at read
    simp only [ByteArray.size_empty,Nat.zero_add,Output.address,read]
    have lt : i < (data.extract 0 lit).size := by simp; omega
    have eq : (data.extract 0 lit)[i]? = some ((data.extract 0 lit)[i]'lt) :=
      Array.getElem?_eq_getElem (xs := (data.extract 0 lit).data) lt
    simp only [eq,ByteArray.getElem_extract,Nat.zero_add]
  apply a.tail fits raw.pointer
  · refine (read_same _ _ ?_).trans a.kind
    intro i l b
    exact raw.outside i (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [← count]
    exact raw.remaining (a.count.trans count.symm)
  exact fun i l b => raw.outside i (by omega) (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast
