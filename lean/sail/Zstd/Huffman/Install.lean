import Zstd.Huffman.WeightList
import Zstd.Huffman.CanonicalState
import Zstd.Huffman.StreamsState

/-! The log and lookup table are the only writes outside the local
    block and FSE frames. The literal and sequence bytes survive. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

  {x y p : Registers} {b c d : RAM} {ws : List Nat} {n : Nat}

namespace Block

def TreeMemory (u : Registers) (work : Nat) (m z : RAM) :=
  ∀ i, (i < sp u-320 ∨ sp u+96 ≤ i) → (i < sp u+212 ∨ sp u+744 ≤ i) →
    (i < u 10+8 ∨ u 10+12 ≤ i) → (i < work+5120 ∨ work+9216 ≤ i) → z i = m i

theorem Canonical.Keep.fixed (kept : Canonical.Keep y p) (fixed : Fixed u y) :
    Fixed u p := by
  apply fixed.keep
  intro i quiet
  apply kept
  simp [volatile] at quiet
  simp
  omega

theorem Canonical.Progress.memory (list : WeightList domain u t r a b ws n (v 10))
    (state : t 10 = u 10) (base : Histogram.Base r x) (bins : Histogram.Bins r b c ws)
    (same : LastWeight.Keep x y) (stable : LastWeight.Stable r c d ws)
    (h : Canonical.Input domain y d (LastWeight.full ws) (LastWeight.log ws))
    (prog : Canonical.Progress y d z (LastWeight.full ws) (LastWeight.full ws)
      (LastWeight.log ws)) :
    TreeMemory u (v 10) a z := by
  have cap := h.cap
  have := h.hi
  have := list.stack
  have := list.input.small
  have := list.state.trans state
  have stackEq := (same 2 (by decide)).trans (base.keep 2 (by decide))
  have work : y 20 = v 10+5120 := by rw [same 20 (by decide),base.work,list.workspace]
  intro i lo hi frame dest
  rw [prog.stable i (by unfold Canonical.Outside; omega) (by unfold Canonical.cell; omega)]
  rw [stable i (by omega) (by omega) (by omega),bins.outside i (by omega)]
  exact list.mem i lo hi

theorem TreeMemory.retain (mem : TreeMemory u (v 10) b z)
    (h : DirectEntry domain v) (above : v 2 ≤ v 10)
    (ctx : CodedFrame domain v m w u a body) (before : Callers v u (frameRAM v a) b) :
    Callers v u (frameRAM v a) z := by
  have := h.top
  have := h.innerTop
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  constructor
  · intro i lo hi
    exact (mem i (.inr (by omega)) (.inr lo) (by omega) (by omega)).trans
      (before.saved i lo hi)
  intro i used
  apply Eq.trans _ (before.outer i used)
  unfold live at used
  exact mem i (by omega) (by omega) (by omega) (by omega)

theorem Canonical.Stable.log (h : DirectEntry domain v)
    (ctx : CodedFrame domain v m w u a body) (above : v 2 ≤ v 10)
    (same : t 2 = sp u) (work : t 20 = v 10+5120)
    (stable : Canonical.Stable t b z n) (small : n ≤ 11) :
    readLE z 4 (u 10+8) = readLE b 4 (u 10+8) := by
  have := h.top
  have := h.innerTop
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  apply read_same
  intro i lo hi
  exact stable i (by unfold Canonical.Outside; omega) (.inl (by omega))

end Block


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
