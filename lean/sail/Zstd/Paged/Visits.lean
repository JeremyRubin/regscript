import Link.Memory
import VerifierFetch

/-! A completed page is observable until the visitor returns. Snapshot
    its bytes at the call, before a later output page can reuse the slot.
    The visitor can change its own state outside the decoder memory. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Delivery where
  offset : Nat
  bytes : List UInt8

def snapshot (m : RAM) (w : Registers) : Delivery :=
  ⟨w 11,(List.range (w 13)).map fun i => m (w 12 + i)⟩

structure PageCall (domain : Nat → Prop) (visit arg : Nat) (w : Registers)
    (target pc : Nat) : Prop where
  handler : visit = address target
  link : w 1 = address pc
  ctx : w 10 = arg
  start : w 11 % 2048 = 0
  live : 0 < w 13
  limit : w 13 ≤ 2048
  endPtr : w 12+w 13 ≤ 2^64
  mapped : Mapped domain (w 13) (w 12)

inductive ThroughPages (domain : Nat → Prop) (visit arg : Nat) :
    (Cpu → List Delivery → Prop) → Cpu → Prop where
  | done {post s} : post s [] → ThroughPages domain visit arg post s
  | memory {post s next} : Link.ThroughMemory text domain next s →
      (∀ t, next t → ThroughPages domain visit arg post t) →
      ThroughPages domain visit arg post s
  | call {post s fuel target pc w m} : Link.AtPC text domain s fuel target w m →
      PageCall domain visit arg w target pc →
      (∀ back t, Ready back t (ptr pc) → Covers back m domain → Restores w t →
        ThroughPages domain visit arg (fun r tail => post r (snapshot m w :: tail)) back) →
      ThroughPages domain visit arg post s

variable {domain : Nat → Prop} {visit arg : Nat} {s : Cpu} {post other : Cpu → List Delivery → Prop}

theorem ThroughPages.bind (run : ThroughPages domain visit arg post s)
    (step : ∀ t pages, post t pages →
      ThroughPages domain visit arg (fun r rest => other r (pages ++ rest)) t) :
    ThroughPages domain visit arg other s := by
  induction run generalizing other with
  | done h => exact step _ [] h
  | memory path _ ih => exact .memory path (fun t ht => ih t ht step)
  | @call post s fuel target pc w m hit h _ ih =>
    refine .call hit h ?_
    intro back t ready ram restored
    exact ih back t ready ram restored (other := fun r pages => other r (snapshot m w :: pages))
      (fun r pages ok => step r (snapshot m w :: pages) ok)

theorem ThroughPages.map (run : ThroughPages domain visit arg post s)
    (step : ∀ t pages, post t pages → other t pages) :
    ThroughPages domain visit arg other s :=
  run.bind fun t pages ok => .done (by rw [List.append_nil]; exact step t pages ok)

/-- The universal quantifier over host returns cannot prove a false
    postcondition by choosing a call with no possible resumption. -/
theorem ThroughPages.nonempty (run : ThroughPages domain visit arg post s) :
    ∃ t pages, post t pages := by
  induction run with
  | done h => exact ⟨_,[],h⟩
  | memory path _ ih =>
    obtain ⟨t,h⟩ := path.nonempty
    exact ih t h
  | @call post s fuel target pc w m hit h _ ih =>
    obtain ⟨back,t,ready,ram,restored,_⟩ := hit.hostReturn m (by decide : 0 < 2^64)
    rw [h.link] at ready
    obtain ⟨r,pages,ok⟩ := ih back t ready ram restored
    exact ⟨r,_,ok⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
