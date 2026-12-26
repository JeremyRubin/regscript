import Zstd.Paged.MatchFrame
import Zstd.Paged.MatchRouteCode
import Zstd.Paged.MatchStable

/-! The two selectors use the same six-bit slot function. The
    halfword store cannot truncate a page number within four MB. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start i n : Nat}

theorem Active.keep (h : Active w t o dist len)
    (same : ∀ j, j ∉ [10,11,12,13,14,15,16,19,20] → u j = t j) :
    Active w u o dist len := by
  refine ⟨⟨(same 2 (by decide)).trans h.stack,?_⟩,(same 9 (by decide)).trans h.distance,
    (same 18 (by decide)).trans h.output,(same 23 (by decide)).trans h.threshold,
    (same 24 (by decide)).trans h.short,(same 26 (by decide)).trans h.remaining,
    (same 27 (by decide)).trans h.page⟩
  intro j q ne free
  refine (same j ?_).trans (h.other j q ne free)
  simp [volatile] at q
  simp [slots] at free
  simp
  omega

theorem subWordSmall (bound : pos < 2^31) (backed : dist ≤ pos) :
    rv.subWord pos dist = pos-dist := by
  change subw pos dist = _
  unfold subw sx
  split <;> omega

theorem twiceSmall (bound : i < 2^31) : rv.left i 1 = 2 * i := by
  change slli i 1 = _
  rw [slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  omega

theorem pageShift (small : i < 64) : rv.leftWord i 11 = i*2048 := by
  change sllw i 11 = _
  rw [sllw,slli,show 11%32 = 11 by decide,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]

theorem arrive.values (h : o.Layout domain) (ptr : w 18 = o.ptr) (slot : w 12 = o.slot i) :
    let r := arrive rv w o.base
    rv.plus (r 13) 24 = o.owner i ∧ r 11 = o.page i ∧
    ∀ j, j ∉ [11,13,14] → r j = w j := by
  have := h.recordTop
  have := h.bufferTop
  have := o.slot_lt i
  refine ⟨?_,?_,?_⟩
  · change rv.plus (rv.plus (w 18) (rv.left (w 12) 1)) 24 = _
    rw [ptr,slot,twiceSmall (by omega)]
    unfold Output.owner
    change ((o.ptr+2*o.slot i)%2^64+24)%2^64 = _
    omega
  · change rv.plus o.base (rv.leftWord (w 12) 11) = _
    rw [slot,pageShift this]
    exact Nat.mod_eq_of_lt (by omega)
  intro j free
  simp at free
  simp only [arrive,put,free,↓reduceIte]

theorem check.status (x y : Nat) :
    rv.ltU (rv.xor x y) 1 = if x = y then 1 else 0 := by
  have zero : x ^^^ y = 0 ↔ x = y := by
    constructor
    · intro eq
      simpa [Nat.xor_assoc] using congrArg (fun z => z ^^^ y) eq
    rintro rfl
    exact Nat.xor_self _
  simp only [rv,sltu,Nat.lt_one_iff,zero]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
