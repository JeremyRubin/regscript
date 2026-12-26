import Zstd.Paged.RouteEffect
import ZstdBlockReturn

/-! A distance of zero cannot become valid by taking the slower
    branch, even when the literal request also fails. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}
variable {step : ZstdBounds.Sequence}

theorem zero (o : Output) (p : Pending) (old : Zstd.Bytes) {step : ZstdBounds.Sequence}
    (bad : step.distance = 0) : run o p old step = none := by
  cases ok : p.take step.literals <;>
    simp [run,ok,Zstd.wireCopy,Zstd.guarded,bad,guard,failure]

theorem fits (hit : Link.AtPC text domain s k pc t m)
    (high : ∀ i, ¬(0 < i ∧ i < 32) → t i < 2^64) : ∀ i, t i < 2^64 := by
  obtain ⟨_,_,ready,_⟩ := hit
  intro i
  by_cases phys : 0 < i ∧ i < 32
  · obtain ⟨word,eq,_⟩ := ready.gprs ⟨i-1,by omega⟩
    change word.toNat = t (i-1+1) at eq
    rw [Nat.sub_add_cancel phys.1] at eq
    rw [← eq]
    exact word.isLt
  exact high i phys

theorem fixedFits (hit : Link.AtPC text domain s k pc t m)
    (fixed : Block.Fixed w t) (bound : ∀ i, w i < 2^64) : ∀ i, t i < 2^64 := by
  apply fits hit
  intro i outside
  rw [fixed.kept i (by simp [volatile]; omega) (by omega) (by simp [Block.slots]; omega)]
  exact bound i

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
