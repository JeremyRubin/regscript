import Zstd.Huffman.LastWeightMemory
import Zstd.Huffman.LastWeightCode

/-! The final weight updates one bin, then the rank-one count is
    read back. Its byte is stored even if the count rejects. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.LastWeight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {domain : Nat → Prop} {t r u : Registers} {a : RAM} {ws : List Nat}
  {text : List Nat} {start fuel : Nat} {s : Cpu}

private theorem chosenInc (prev : Chosen r u ws) (op : Alu) (bin : Nat) :
    let v := locate op u
    Chosen r (put (put v 7 (op.signed 32 bin)) 7 (op.plus (op.signed 32 bin) 1)) ws := by
  refine ⟨?_,prev.count,prev.depth,prev.weight,prev.two⟩
  intro j free
  have same := prev.keep j free
  simp at free
  simp only [locate,put,free,↓reduceIte,same]

theorem StoreCode.bump (code : StoreCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+584) u (logged t a ws))
    (h : Input domain t r a ws) (prev : Chosen r u ws) :
    ∃ v, Chosen r v ws ∧ Link.AtPC text domain s (fuel+6) (start+590) v (counted t a ws) := by
  have go := hit.then_tail image (by decide) (code.slot rv _)
  have := h.lastBound
  have := h.top
  have := h.small
  have cap : ws.count (last ws) ≤ ws.length := List.count_le_length
  have addr : rv.plus (locate rv u 6) 0 = Histogram.slot t (last ws) := by
    change add (add (add (u 2) 472) (slli (u 5) 2)) 0 = _
    rw [prev.keep 2 (by decide),h.sp,prev.weight,Histogram.slot,slli,Nat.shiftLeft_eq]
    unfold add
    omega
  have bin := h.loggedBin (last ws) h.lastBound
  have value : rv.low (rv.plus (rv.signed 32 (ws.count (last ws))) 1) = ws.count (last ws)+1 := by
    rw [show rv.signed 32 (ws.count (last ws)) = ws.count (last ws) from if_pos (by omega)]
    change add _ _ % 2^32 = _
    unfold add
    omega
  refine ⟨_,chosenInc prev rv (ws.count (last ws)),?_⟩
  apply go.then_segment image (k := 3) (by decide)
  rw [code.increment,addr]
  exact Link.Reaches.load (h.mapped _ h.lastBound) bin
    (Link.Reaches.store value (Link.Reaches.tail _ _ _ _))

structure Saved (t r v : Registers) (ws : List Nat) : Prop where
  keep : Keep r v
  depth : v 17 = log ws
  weight : v 5 = last ws
  count : v 6 = ones ws
  weights : v 7 = t 2+212
  two : v 16 = 2

theorem StoreCode.save (code : StoreCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+590) u (counted t a ws))
    (h : Input domain t r a ws) (prev : Chosen r u ws) :
    ∃ v, Saved t r v ws ∧ Link.AtPC text domain s (fuel+5)
      (if ones ws < 2 then start+502 else start+595) v (finished t a ws) := by
  have := h.oneBound
  have := h.lastBound
  have := h.top
  have := h.small
  have sp := (prev.keep 2 (by decide)).trans h.sp
  have ptr : rv.plus (u 2) 212 = t 2+212 := by rw [sp]; exact Nat.mod_eq_of_lt (by omega)
  let v := rank rv u (ones ws)
  have addr : rv.plus (v 15) 0 = t 2+212+ws.length := by
    change rv.plus (rv.plus (rv.plus (u 2) 212) (u 15)) 0 = _
    rw [ptr,prev.count,h.length]
    change add (add _ _) 0 = _
    unfold add
    omega
  have rank1 : v 6 = ones ws := if_pos (by omega : ones ws < 2^(32-1))
  refine ⟨v,⟨?_,prev.depth,prev.weight,rank1,ptr,prev.two⟩,?_⟩
  · intro j free
    have same := prev.keep j free
    simp at free
    simp only [v,rank,put,free,↓reduceIte,same]
  apply hit.then_segment image (by decide)
  have bin : rv.plus (u 2) 476 = Histogram.slot t 1 := by
    rw [sp,Histogram.slot]
    exact Nat.mod_eq_of_lt (by omega)
  rw [code.check,bin]
  refine Link.Reaches.load (h.mapped 1 (by decide))
    (show readLE (counted t a ws) 4 (Histogram.slot t 1) = ones ws from h.bin _ (by decide)) ?_
  dsimp only
  rw [show rv.plus (rank rv u (ones ws) 15) 0 = t 2+212+ws.length from addr,prev.weight,
    show rank rv u (ones ws) 6 = ones ws from rank1,prev.two]
  refine Link.Reaches.store (show rv.byte (last ws) = last ws from Nat.mod_eq_of_lt (by omega)) ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.LastWeight
