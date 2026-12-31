import ZstdPC
import Zstd.Sequence.CopyMatchCode
import Zstd.Sequence.CopyMatchRAM
import VerifierFetch
import Link.Effects

/-! A match can reuse registers s3, s7 and s8. The stack slot
holding the source address must survive the first short copy. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Input (domain : Nat → Prop) (w : Registers) (p d n : Nat) : Prop where
  stack : w 2+40 < 2^64
  slot : Mapped domain 8 (w 2+32)
  base : w 12+w 22 = p
  dist : w 23 = d
  len : w 21 = n
  pos : 0 < d
  backed : d ≤ p
  nonempty : 0 < n
  narrow : d < 2^31
  total : w 22+n < 2^31
  out : w 8 < 2^64
  room : p+n < 2^64
  bytes : Mapped domain (d+n) (p-d)
  apart : w 2+40 ≤ p-d ∨ p+n ≤ w 2+32

def Held (w t : Registers) : Prop :=
  ∀ i, i ≠ 1 → volatile i = false → i ∉ [19,23,24] → t i = w i

structure Active (w t : Registers) (p : Nat) : Prop where
  held : Held w t
  dst : t 24 = p

def spilled (m : RAM) (stack p d : Nat) := storeLE m 8 (stack+32) (p-d)

def Done (domain : Nat → Prop) (w : Registers) (m : RAM) (s : Cpu) : Prop :=
  ∃ k t, Held w t ∧ t 10 = w 8 ∧ t 11 = w 22+w 21 ∧
    Link.AtPC text domain s k (ZstdPC.block+952) t m

variable {domain : Nat → Prop} {s : Cpu} {w v r t : Registers} {m : RAM}
  {fuel pc p d n k src dst dest : Nat} {post : Cpu → Prop}

theorem Active.stack (h : Active w t p) : t 2 = w 2 := h.held 2 (by decide) rfl (by decide)

theorem Active.len (h : Active w t p) : t 21 = w 21 := h.held 21 (by decide) rfl (by decide)

theorem Active.update (h : Active w t p)
    (keep : ∀ i, i ∉ [10,11,12,19,23] → r i = t i) : Active w r p := by
  refine ⟨?_,(keep 24 (by decide)).trans h.dst⟩
  intro i notLink quiet free
  rw [keep i (by simp [volatile] at quiet; simp at free; simp; omega)]
  exact h.held i notLink quiet free

theorem Active.restore (h : Active w t p) (back : Restores t r) : Active w r p :=
  ⟨fun i l q f => (back i l q).trans (h.held i l q f),(back 24 (by decide) rfl).trans h.dst⟩

theorem narrow (x : Nat) (bound : x < 2^31) : rv.right (rv.left x 32) 32 = x := by
  change slli x 32 >>> 32 = x
  rw [slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem started (ready : Ready s t (ptr pc)) (ram : Covers s m domain)
    (positive : 0 < k)
    (step : runSegment (loadLinked text 0) rv k pc t = .tail (address dest) r) :
    Link.AtPC text domain s k dest r m := by
  apply verifier_image.segment (v := r) (after := m) positive ready ram
  rw [step]
  exact Link.Reaches.tail _ _ _ _

theorem Input.call (h : Input domain w p d n)
    (hit : Link.AtPC text domain s fuel pc t m)
    (target : Replay.callTarget (loadLinked text 0) pc = some (address 49152))
    (toDst : t 10 = dst) (fromSrc : t 11 = src) (amount : t 12 = k)
    (lo : p-d ≤ src) (apart : src+k ≤ dst) (hi : dst+k ≤ p+n)
    (cont : ∀ back r, Ready back r (ptr (pc+2)) →
      Covers back (Link.moveBytes m dst src k) domain → Restores t r →
      Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  have jump := hit.then_tail verifier_image (by decide) (Replay.direct_call target t)
  have := h.room
  have := h.backed
  refine Link.ThroughMemory.copy jump (pc := pc+2) ?_ ?_
  · refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_⟩
    all_goals simp only [put,show (10:Nat) ≠ 1 by decide,show (11:Nat) ≠ 1 by decide,
      show (12:Nat) ≠ 1 by decide,↓reduceIte,toDst,fromSrc,amount]
    all_goals first | omega | exact fun i a b => h.bytes i (by omega) (by omega)
  intro back r ready ram same
  change Covers back (Link.moveBytes m (t 10) (t 11) (t 12)) domain at ram
  rw [toDst,fromSrc,amount] at ram
  exact cont back r ready ram (fun i l q => (same i l q).trans (if_neg l))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.CopyMatch
