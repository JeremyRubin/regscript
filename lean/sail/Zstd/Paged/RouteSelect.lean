import Zstd.Paged.RouteCurrent
import Zstd.Paged.MatchOutput
import Zstd.Sequence.DistanceVerifier

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}


private theorem add (x y : Nat) (small : x+y < 2^31) : rv.addWord x y = x+y := by
  change addw _ _ = _
  rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos small]

theorem select (hit : Link.AtPC text domain s fuel (ZstdPC.block+1182) w m)
    (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos)
    (ptr : w 8 = o.ptr) (paged : o.start ≠ 0) (size : pos+w 22+w 21 ≤ o.size) :
    Selected domain s w m pos := by
  have := h.recordTop
  have := h.limit
  let a := Block.distanceLoad rv w o.start pos
  have loaded : Link.AtPC text domain s (fuel+3) (ZstdPC.block+1185) a m := by
    apply hit.then_segment verifier_image (by decide)
    rw [← Verifier.code,zstd_sequence_distance.load,ptr,
      show rv.plus o.ptr 16 = o.ptr+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus o.ptr 8 = o.ptr+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i l b => h.record i (by omega) (by omega)) st.start ?_
    refine Link.Reaches.load (fun i l b => h.record i (by omega) (by omega)) atPos.position ?_
    rw [if_neg paged]
    exact Link.Reaches.tail _ _ _ _
  let b := put a 10 (pos%2048)
  have off := zstd_paged_route.offset rv a
  dsimp only at off
  rw [show a 10 = pos from if_pos (show pos < 2^31 by omega),
    show rv.mask pos 2047 = pos%2048 from Nat.and_two_pow_sub_one_eq_mod _ 11,
    show put a 10 (pos%2048) 10 = pos%2048 from rfl] at off
  have keep (i : Nat) (free : i ∉ [10,11,12,13]) : b i = w i := by
    simp at free
    simp only [b,a,Block.distanceLoad,put,free,↓reduceIte]
  by_cases edge : pos%2048 = 0
  · rw [if_pos edge] at off
    refine ⟨fuel+5,b,keep,?_⟩
    rw [if_neg (by unfold Local; omega)]
    exact loaded.then_tail verifier_image (by decide) off
  rw [if_neg edge] at off
  have mid := loaded.then_tail verifier_image (by decide) off
  let t := lengths rv b
  have locals (i : Nat) (free : i ∉ [10,11,12,13]) : t i = w i := by
    refine Eq.trans ?_ (keep i free)
    simp at free
    simp only [t,lengths,put,free,↓reduceIte]
  have available : t 11 = pos%2048+w 22 := add (pos%2048) (w 22) (by omega)
  have total : t 12 = pos%2048+w 22+w 21 := by
    change rv.addWord (t 11) (w 21) = _
    rw [available,add _ _ (by omega)]
  have test := zstd_paged_route.room rv b
  dsimp only at test
  rw [show lengths rv b 13 = 2048 from rfl] at test
  unfold t at total
  rw [total] at test
  by_cases cross : 2048 < pos%2048+w 22+w 21
  · rw [if_pos cross] at test
    refine ⟨fuel+10,t,locals,?_⟩
    rw [if_neg (by unfold Local; omega)]
    exact mid.then_tail verifier_image (by decide) test
  rw [if_neg cross] at test
  have within := mid.then_tail verifier_image (by decide) test
  have back := zstd_paged_route.source rv t
  rw [available,locals 23 (by decide)] at back
  by_cases prior : pos%2048+w 22 < w 23
  · rw [if_pos prior] at back
    refine ⟨fuel+11,t,locals,?_⟩
    rw [if_neg (by unfold Local; omega)]
    exact within.then_tail verifier_image (by decide) back
  rw [if_neg prior] at back
  exact current (within.then_tail verifier_image (by decide) back) locals rfl available
    ⟨edge,by omega,by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
