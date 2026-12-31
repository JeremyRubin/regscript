import Zstd.Huffman.Counted
import Zstd.Huffman.LastWeight

/-! The final symbol occupies the one byte reserved after at most
    255 explicit weights. The tree log is local to the decoder. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}

  {j : Registers} {ws : List Nat} {b : RAM}

namespace Block.LastWeight

theorem Keep.fixed (kept : Keep t r) (prev : Fixed u t) : Fixed u r := by
  apply prev.keep
  intro i quiet
  apply kept
  simp [volatile] at quiet
  simp
  omega

theorem Stable.callers (stable : Stable t a b ws) (h : DirectEntry domain v)
    (ctx : CodedFrame domain v m w u z body) (small : ws.length ≤ 255)
    (fixed : Fixed u t) (frame : t 10 = u 10) (before : Callers v u (frameRAM v z) a) :
    Callers v u (frameRAM v z) b := by
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.state
  have := fixed.stack
  have := h.innerTop
  constructor
  · intro i lo hi
    exact (stable i (by omega) (by omega) (by omega)).trans (before.saved i lo hi)
  intro i used
  apply Eq.trans _ (before.outer i used)
  unfold live at used
  exact stable i (by omega) (by omega) (by omega)

theorem Stable.fullBytes (stable : Stable t a b ws) (result : Success t j b ws)
    (input : Histogram.Input domain t z ws) (bins : Histogram.Bins t z a ws)
    (above : t 2+520 ≤ t 10) :
    ∀ i x, (full ws)[i]? = some x → (b (t 2+212 + i)).toNat = x := by
  intro i x value
  by_cases inside : i < ws.length
  · rw [full,List.getElem?_append_left inside] at value
    have := input.small
    rw [stable _ (by omega) (by omega) (by omega),bins.outside _ (by omega)]
    exact input.data i x value
  rw [full,List.getElem?_append_right (by omega)] at value
  have endOf : i = ws.length := by
    have := (List.getElem?_eq_some_iff.mp value).choose
    simp only [List.length_cons,List.length_nil] at this
    omega
  subst i
  simp at value
  exact result.finalByte.trans value

end Block.LastWeight

open Classical Block in
theorem CodedFrame.ranked (ctx : CodedFrame domain v m w u a body)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (input : Histogram.Input domain t z ws) (fixed : Fixed u t)
    (frame : t 10 = u 10) (callers : Callers v u (frameRAM v a) z)
    (result : Histogram.Result text domain s ZstdPC.block t z ws) :
    if Histogram.valid ws ∧ LastWeight.valid ws then
      ∃ r j c d k, Histogram.Base t r ∧ Histogram.Bins t z c ws ∧
        LastWeight.Keep r j ∧ LastWeight.Stable t c d ws ∧ LastWeight.Success t j d ws ∧
        (∀ i x, (LastWeight.full ws)[i]? = some x → (d (t 2+212 + i)).toNat = x) ∧
        Fixed u j ∧ Callers v u (frameRAM v a) d ∧ Link.AtPC text domain s k (ZstdPC.block+597) j d
    else DirectFailure domain v pc s := by
  have run := ctx.counted h link fixed callers result
  split at run
  case isFalse bad =>
    rw [if_neg (fun ok => bad ok.1)]
    exact run
  next counted =>
  obtain ⟨r,c,k,base,bins,total,kept,saved,go⟩ := run
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  have := fixed.stack
  have above : t 2+520 ≤ t 10 := by omega
  obtain ⟨n,j,d,same,stable,done⟩ :=
    zstdLastWeight go input base bins total counted (by omega) above
  have safe := same.fixed kept
  have out := stable.callers h ctx input.small fixed frame saved
  split at done
  · next complete =>
    rw [if_pos ⟨counted,complete⟩]
    exact ⟨r,j,c,d,n,base,bins,same,stable,done.1,
      stable.fullBytes done.1 input bins above,safe,out,done.2⟩
  next invalid =>
    rw [if_neg (fun ok => invalid ok.2)]
    exact ctx.reject h link safe out done


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
