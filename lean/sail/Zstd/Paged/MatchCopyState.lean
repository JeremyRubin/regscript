import Zstd.Paged.MatchPeriod
import Zstd.Paged.Resume
import RegScript.RV.Transfer

/-! Source and destination may lie in either physical order. The
    initial copy needs only one non-overlapping period. Additional
    copies read a prefix already written in the destination. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

structure Span (domain : Nat → Prop) (dst src dist n : Nat) : Prop where
  room : dst+n ≤ 2^64
  bound : src+n ≤ 2^64
  target : Mapped domain n dst
  source : Mapped domain n src
  pos : 0 < dist
  live : 0 < n
  narrow : n ≤ 2048
  small : dist ≤ 16384
  apart : src+min dist n ≤ dst ∨ dst+min dist n ≤ src

def Held (w t : Registers) : Prop :=
  ∀ j, j ≠ 1 → volatile j = false → j ∉ [21,22,25] → t j = w j

structure CopyRegs (w t : Registers) (dst dist n : Nat) : Prop where
  held : Held w t
  dst : t 20 = dst
  dist : t 9 = dist
  n : t 8 = n

def Done (domain : Nat → Prop) (w : Registers) (m : RAM) (s : Cpu) :=
  ∃ r, Held w r ∧ Resume domain s (ZstdPC.copy+194) r m

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {dst src n k x y : Nat} {post : Cpu → Prop}

theorem CopyRegs.keep (h : CopyRegs w t dst dist n)
    (same : ∀ j, j ∉ [10,11,12,21,22,25] → u j = t j) :
    CopyRegs w u dst dist n := by
  refine ⟨?_,(same 20 (by decide)).trans h.dst,(same 9 (by decide)).trans h.dist,
    (same 8 (by decide)).trans h.n⟩
  intro j a q free
  refine (same j ?_).trans (h.held j a q free)
  simp [volatile] at q
  simp at free
  simp
  omega

theorem CopyRegs.restore (h : CopyRegs w t dst dist n) (same : Restores t r) :
    CopyRegs w r dst dist n :=
  ⟨fun j a q free => (same j a q).trans (h.held j a q free),
    (same 20 (by decide) rfl).trans h.dst,(same 9 (by decide) rfl).trans h.dist,
    (same 8 (by decide) rfl).trans h.n⟩

theorem Span.call (h : Span domain dst src dist n)
    (hit : Link.AtPC text domain s fuel pc t m)
    (target : Replay.callTarget code pc = some (address 49152))
    (toDst : t 10 = x) (fromSrc : t 11 = y) (amount : t 12 = k)
    (lo : dst ≤ x) (hi : x+k ≤ dst+n)
    (inside : src ≤ y ∧ y+k ≤ src+n ∨ dst ≤ y ∧ y+k ≤ dst+n)
    (apart : x+k ≤ y ∨ y+k ≤ x)
    (cont : ∀ back r, Ready back r (ptr (pc+2)) →
      Covers back (Link.moveBytes m x y k) domain → Restores t r →
      Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  have jump := hit.then_tail verifier_image (by decide) (Replay.direct_call target t)
  have := h.room
  have := h.bound
  refine Link.ThroughMemory.copy jump (pc := pc+2) ?_ ?_
  · refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_⟩
    all_goals simp only [put,show (10:Nat) ≠ 1 by decide,show (11:Nat) ≠ 1 by decide,
      show (12:Nat) ≠ 1 by decide,↓reduceIte,toDst,fromSrc,amount]
    · omega
    · exact fun j a b => h.target j (by omega) (by omega)
    · omega
    · rcases inside with old | fresh
      · exact fun j a b => h.source j (by omega) (by omega)
      exact fun j a b => h.target j (by omega) (by omega)
    exact apart
  intro back r ready ram same
  change Covers back (Link.moveBytes m (t 10) (t 11) (t 12)) domain at ram
  rw [toDst,fromSrc,amount] at ram
  exact cont back r ready ram (fun i l q => (same i l q).trans (if_neg l))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
