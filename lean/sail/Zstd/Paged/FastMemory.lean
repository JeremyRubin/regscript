import Zstd.Paged.FastSpan

/-! The inline copy uses physical addresses in a single page. On
    buffer bytes its effect equals one successful match fragment,
    without changing the owner's halfword or writing last_use. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Fast

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open FourHNative (nativeSchedule)
open ZstdMatch (pagePieces copyPieces)

variable {domain : Nat → Prop} {o : Output} {m a z initial bytes : RAM} {s : Cpu}
  {w v u : Registers} {pos lit len dist stack fuel : Nat} {input output : Zstd.Bytes}

def matched (o : Output) (m : RAM) (stack pos lit len dist : Nat) :=
  let p := o.address pos + lit
  nativeSchedule.run (Block.CopyMatch.spilled m stack p dist) p dist len

theorem matched.keep (h : Span o pos lit len dist) {i : Nat}
    (spill : i < stack+32 ∨ stack+40 ≤ i)
    (away : i < o.address pos+lit ∨ o.address pos+lit+len ≤ i) :
    matched o m stack pos lit len dist i = m i := by
  let p := o.address pos+lit
  let z := Block.CopyMatch.spilled m stack p dist
  rw [matched,FourHNative.copy_effect _ _ _ _ h.positive]
  change (if p ≤ i ∧ i < p+len then z (p-dist+(i-p)%dist) else z i) = m i
  rw [if_neg (by unfold p; omega)]
  exact store_outside _ _ _ _ _ spill

theorem matched.buffer (layout : o.Layout domain) (h : Span o pos lit len dist)
    (above : stack+40 ≤ o.base)
    (before : o.Buffer m initial bytes (pos+lit)) :
    o.Buffer (matched o m stack pos lit len dist) initial
      (ZstdCopy.copy bytes (pos+lit) dist len) (pos+lit+len) := by
  obtain ⟨room,src,prior,dstEq,srcEq,valid,_⟩ := h.fields
  have live : pos+lit < o.size := by have := h.live; have := h.size; omega
  have copied := Match.copied.buffer layout before live h.positive prior valid room src
  have prep := Match.preparedRAM.buffer layout live before dist
  have eq (i : Nat) (lo : o.base ≤ i) (hi : i < o.base+131072) :
      Match.preparedRAM o m (pos+lit) dist i = m i := by
    rw [← Nat.add_sub_of_le lo,prep _ (by omega),before _ (by omega)]
  intro i hi
  refine Eq.trans ?_ (copied i hi)
  rw [Match.copied,Match.period,dstEq,srcEq,matched,FourHNative.copy_effect _ _ _ _ h.positive]
  let p := o.address pos+lit
  let z := Block.CopyMatch.spilled m stack p dist
  change (if p ≤ o.base + i ∧ o.base + i < p+len then
    z (p-dist+(o.base + i-p)%dist) else z (o.base + i)) = _
  have limits : o.base ≤ p-dist ∧ p+len ≤ o.base+131072 := h.range
  split
  · have := Nat.mod_lt (o.base + i-p) h.positive
    rw [eq _ (by unfold p at *; omega) (by unfold p at *; omega)]
    exact store_outside _ _ _ _ _ (by omega)
  rw [eq _ (by omega) (by omega)]
  exact store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Fast
