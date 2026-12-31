import VerifierFetch
import ZstdFseWidth
import ZstdFseWidthVerifier
import ZstdFseRefill
import ZstdFseRefillVerifier

/-! Join the width calculation with the refill. Even when no input is
    consumed, register 24 points at the next unread byte on entry to
    the threshold test. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def fieldBytes (w : Registers) :=
  let width := (w 19+1).log2
  if w 30 ≥ width then 0 else refillCount (w 30) width

structure FieldReady (w : Registers) (m : RAM) (t : Registers) : Prop where
  width : t 22 = (w 19+1).log2
  low : 1 ≤ t 22
  high : t 22 ≤ 9
  enough : t 22 ≤ t 30
  tight : t 30 < t 22 + 8
  room : w 13 < w 15
  size : fieldBytes w ≤ w 9
  left : t 9 = w 9 - fieldBytes w
  next : t 24 = w 21 + fieldBytes w
  available : t 30 = w 30 + 8 * fieldBytes w
  word : t 18 = readLE m (fieldBytes w) (w 21) * 2^w 30 + w 18
  fits : t 18 < 2^t 30
  kept : ∀ i, i ≠ 9 → i ≠ 11 → i ≠ 18 → i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 30 → t i = w i

def FieldShort (w : Registers) := w 13 ≥ w 15 ∨ w 9 < fieldBytes w

instance (w : Registers) : Decidable (FieldShort w) := by unfold FieldShort; infer_instance

variable {domain : Nat → Prop} {w t u : Registers} {m : RAM} {s : Cpu} {fuel : Nat}

private theorem WidthReady.cached (h : WidthReady w t) (ptr : t 24 = w 21)
    (enough : w 30 ≥ (w 19+1).log2) (room : w 13 < w 15)
    (small : w 30 < 8) (fits : w 18 < 2^w 30) : FieldReady w m t := by
  have bits := h.kept 18 (by decide) (by decide) (by decide)
  have av := h.kept 30 (by decide) (by decide) (by decide)
  have width := h.value
  have zero : fieldBytes w = 0 := if_pos enough
  refine ⟨width,h.low,h.high,by omega,by omega,room,by omega,?_,?_,?_,?_,?_,?_⟩
  · rw [zero,Nat.sub_zero]; exact h.kept 9 (by decide) (by decide) (by decide)
  · rw [zero]; exact ptr
  · rw [zero]; exact av
  · simp [zero,readLE,bits]
  · rwa [bits,av]
  exact fun i _ b _ _ e _ g _ => h.kept i b e g

private theorem WidthReady.refilled (h : WidthReady w t) (room : w 13 < w 15)
    (need : ¬w 30 ≥ (w 19+1).log2) (size : fieldBytes w ≤ w 9)
    (out : Refilled t m u (fieldBytes w)) : FieldReady w m u := by
  have width := out.width.trans h.value
  have left := h.kept 9 (by decide) (by decide) (by decide)
  have ptr := h.kept 21 (by decide) (by decide) (by decide)
  have av := h.kept 30 (by decide) (by decide) (by decide)
  have data := h.kept 18 (by decide) (by decide) (by decide)
  have available := out.available.trans (congrArg (· + 8 * fieldBytes w) av)
  have bound : u 22 ≤ u 30 ∧ u 30 < u 22+8 := by
    have := h.high
    have := h.value
    rw [available,fieldBytes,if_neg need,refillCount]
    split <;> omega
  refine ⟨width,by rw [out.width]; exact h.low,by rw [out.width]; exact h.high,
    bound.1,bound.2,room,size,by rw [out.left,left],by rw [out.next,ptr],available,
    by rw [out.word,ptr,av,data],out.fits,?_⟩
  exact fun i a b c d e f g j => (out.kept i a b c d f g j).trans (h.kept i b e g)

theorem zstdFseField (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+68) w m)
    (h : WidthMasks w) (live : 0 < w 19) (small : w 19 ≤ 512)
    (pos : 0 < w 21) (fits : w 21 + w 9 < 2^64) (mapped : Mapped domain (w 9) (w 21))
    (cached : w 30 < 8) (bits : w 18 < 2^w 30) :
    ∃ n t, n ≤ 58 ∧
      if FieldShort w then
        (∀ i, i ≠ 11 → i ≠ 22 → i ≠ 23 → i ≠ 24 → t i = w i) ∧
          Link.AtPC text domain s (fuel+n) (ZstdPC.readFse+20) t m
      else FieldReady w m t ∧ Link.AtPC text domain s (fuel+n) (ZstdPC.readFse+122) t m := by
  have check := zstd_fse_width.run verifier_image hit h live small (by omega)
  by_cases full : w 13 ≥ w 15
  · rw [if_pos full] at check
    exact ⟨1,w,by decide,by rw [if_pos (show FieldShort w from .inl full)]; exact ⟨fun _ _ _ _ _ => rfl,check⟩⟩
  rw [if_neg full] at check
  obtain ⟨r,width,next⟩ := check
  by_cases enough : w 30 ≥ (w 19+1).log2
  · rw [if_pos enough] at next
    have ok : ¬FieldShort w := by unfold FieldShort fieldBytes; rw [if_pos enough]; omega
    refine ⟨30,r,by decide,?_⟩
    rw [if_neg ok]
    exact ⟨width.cached next.1 enough (by omega) cached bits,next.2⟩
  rw [if_neg enough] at next
  have av := width.kept 30 (by decide) (by decide) (by decide)
  have left := width.kept 9 (by decide) (by decide) (by decide)
  have ptr := width.kept 21 (by decide) (by decide) (by decide)
  have data := width.kept 18 (by decide) (by decide) (by decide)
  have eq := width.value
  have count : refillCount (r 30) (r 22) = fieldBytes w := by
    rw [av,eq,fieldBytes,if_neg enough]
  obtain ⟨n,t,b,res⟩ := zstd_fse_refill.run verifier_image next.2 (by omega) (by omega)
    (by rwa [left,ptr]) (by omega) width.high (by rwa [data,av])
  rw [count,left] at res
  refine ⟨28+n,t,by omega,?_⟩
  rw [← Nat.add_assoc]
  split
  · next short =>
    rw [if_pos (short.resolve_left full)] at res
    exact ⟨fun i a b c d => (res.1 i a c d).trans (width.kept i a b d),res.2⟩
  next ok =>
    have size : ¬w 9 < fieldBytes w := fun bad => ok (.inr bad)
    rw [if_neg size] at res
    exact ⟨width.refilled (by omega) enough (by omega) res.1,res.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
