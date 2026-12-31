import VerifierFetch
import Zstd.Paged.MatchPieceVerifier
import Zstd.Paged.MatchMark
import RegScript.ZstdMatch

/-! Compute the exact fragment length and its two physical addresses. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}


private theorem remaining (n : Nat) : rv.minus 2048 (n%2048) = 2048-n%2048 := by
  change sub 2048 _ = _
  unfold sub
  omega

private theorem destinationLength (hit : Link.AtPC text domain s fuel (ZstdPC.copy+103) t m)
    (h : Prepared w t o pos dist len) (bound : len ≤ 4000000) :
    ∃ k u, u 8 = min len (2048-pos%2048) ∧ (∀ j, j ∉ [8,10] → u j = t j) ∧
      Link.AtPC text domain s k (ZstdPC.copy+107) u m := by
  let a := put (put t 10 (2048-pos%2048)) 8 len
  have test := pieceCode.dest rv t
  dsimp only at test
  rw [h.page,h.remaining,h.offset,remaining,show rv.plus len 0 = len from Nat.mod_eq_of_lt
    (by omega),show put (put t 10 (2048-pos%2048)) 8 len 10 = 2048-pos%2048 from rfl] at test
  by_cases short : len < 2048-pos%2048
  · rw [if_pos short] at test
    refine ⟨_,_,(Nat.min_eq_left (by omega : len ≤ 2048-pos%2048)).symm,?_,hit.then_tail verifier_image
      (k := 3) (by decide) test⟩
    intro j free
    simp at free
    simp only [put,free,↓reduceIte]
  rw [if_neg short] at test
  have next := hit.then_tail verifier_image (k := 3) (by decide) test
  have last := pieceCode.destEnd rv a
  rw [show a 10 = 2048-pos%2048 from rfl,
    show rv.plus (2048-pos%2048) 0 = 2048-pos%2048 from Nat.mod_eq_of_lt (by omega)] at last
  refine ⟨_,_,(Nat.min_eq_right (by omega : 2048-pos%2048 ≤ len)).symm,?_,
    next.then_tail verifier_image (k := 1) (by decide) last⟩
  intro j free
  simp at free
  simp only [a,put,free,↓reduceIte]

private theorem sourceLength (hit : Link.AtPC text domain s fuel (ZstdPC.copy+107) t m)
    (page : t 27 = 2048) (src : t 12 = pos-dist)
    (size : t 8 = min len (2048-pos%2048)) :
    ∃ k u, u 8 = ZstdMatch.pieceLength pos dist len ∧ u 10 = (pos-dist)%2048 ∧
      (∀ j, j ∉ [8,10,12] → u j = t j) ∧ Link.AtPC text domain s k (ZstdPC.copy+111) u m := by
  let off := (pos-dist)%2048
  let a := put (put t 10 off) 12 (2048-off)
  have test := pieceCode.src rv t
  dsimp only at test
  rw [page,src,show rv.mask (pos-dist) 2047 = off from Nat.and_two_pow_sub_one_eq_mod _ 11,
    show rv.minus 2048 off = 2048-off from remaining _] at test
  change runSegment _ _ _ _ _ = if t 8 < 2048-off then _ else _ at test
  unfold ZstdMatch.pieceLength
  by_cases short : t 8 < 2048-off
  · rw [if_pos short] at test
    rw [Nat.min_eq_left (show min len (2048-pos%2048) ≤ 2048-off by omega)]
    refine ⟨_,a,size,rfl,?_,hit.then_tail verifier_image (by decide) test⟩
    intro j free
    simp at free
    simp only [a,put,free,↓reduceIte]
  rw [if_neg short] at test
  have next := hit.then_tail verifier_image (by decide) test
  have last := pieceCode.srcEnd rv a
  rw [show a 12 = 2048-off from rfl,
    show rv.plus (2048-off) 0 = 2048-off from Nat.mod_eq_of_lt (by omega)] at last
  rw [Nat.min_eq_right (show 2048-off ≤ min len (2048-pos%2048) by omega)]
  refine ⟨_,put a 8 (2048-off),rfl,rfl,?_,
    next.then_tail verifier_image (k := 1) (by decide) last⟩
  intro j free
  simp at free
  simp only [a,put,free,↓reduceIte]

theorem piece (hit : Link.AtPC text domain s fuel (ZstdPC.copy+103) t m)
    (layout : o.Layout domain) (st : o.Stored m)
    (h : Prepared w t o pos dist len) (bound : len ≤ 4000000) :
    ∃ k u, u 8 = ZstdMatch.pieceLength pos dist len ∧
      u 20 = o.address pos ∧ u 21 = o.address (pos-dist) ∧
      (∀ j, j ∉ [8,10,12,20,21] → u j = t j) ∧
      Link.AtPC text domain s k (ZstdPC.copy+116) u m := by
  obtain ⟨_,_,n,same,go⟩ := destinationLength hit h bound
  obtain ⟨k,r,count,off,keep,load⟩ := sourceLength (pos := pos) (dist := dist) go
    ((same 27 (by decide)).trans h.page) ((same 12 (by decide)).trans h.source) n
  have kept (j : Nat) (free : j ∉ [8,10,12]) : r j = t j :=
    (keep j free).trans (same j (by simp at free; simp; omega))
  have := layout.recordTop
  have := layout.bufferTop
  have := o.slot_lt (pos/2048)
  have slot := o.slot_lt ((pos-dist)/2048)
  refine ⟨k+5,positionRegs rv r o.base,count,?_,?_,?_,?_⟩
  · change rv.plus (r 11) (r 20) = _
    rw [kept 11 (by decide),kept 20 (by decide),h.current,h.offset]
    exact Nat.mod_eq_of_lt (by unfold Output.page; omega)
  · change rv.plus (rv.plus o.base (r 10)) (rv.leftWord (r 14) 11) = _
    rw [kept 14 (by decide),h.slot,pageShift slot,off]
    change ((o.base+(pos-dist)%2048)%2^64 + _)%2^64 = _
    unfold Output.address Output.page
    omega
  · intro j free
    have old := kept j (by simp at free; simp; omega)
    simp at free
    simp only [positionRegs,put,free,↓reduceIte,old]
  apply load.then_segment verifier_image (by decide)
  have code : PieceCode (loadLinked text 0) ZstdPC.copy := pieceCode
  rw [code.pointers,kept 18 (by decide),h.output,
    show rv.plus o.ptr 0 = o.ptr from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun j l b => layout.record j (by omega) (by omega)) st.base
    (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
