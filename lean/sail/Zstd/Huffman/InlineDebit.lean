import VerifierFetch
import Zstd.Huffman.InlineChunkVerifier
import Zstd.Sequence.StatesBits

/-! After writing a group the machine reloads its stream's budget.
    A successful debit commits one uint32. Failure skips the store. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {work frame dst log n left used fuel : Nat}

theorem debit (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1337) u m)
    (fits : u 13+12 ≤ 2^64) (slot : Mapped domain 4 (u 13+8))
    (value : readLE m 4 (u 13+8) = left) (small : left < 2^31)
    (count : u 14 = n) (chunk : u 17 = min 5 n) (len : n < 2^31) :
    if left < u 5 then
      Link.AtPC Verifier.text domain s (fuel+2) (ZstdPC.block+502) (put u 16 left) m
    else ∃ v, v 16 = left-u 5 ∧ v 14 = n-min 5 n ∧
      (∀ i, i ∉ [14,16] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+6)
        (if 5 < n then ZstdPC.block+1271 else ZstdPC.block+1343) v (storeLE m 4 (u 13+8) (left-u 5)) := by
  have code : DebitCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_debit
  have addr : rv.plus (u 13) 8 = u 13+8 := Nat.mod_eq_of_lt (by omega)
  have reload : Link.AtPC Verifier.text domain s (fuel+2)
      (if left < u 5 then ZstdPC.block+502 else ZstdPC.block+1339) (put u 16 left) m := by
    apply hit.then_segment verifier_image (by decide)
    rw [code.reload,addr]
    refine Link.Reaches.load slot value ?_
    rw [show rv.signed 32 left = left from if_pos small]
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i test
  · rw [if_pos test] at reload
    exact reload
  rw [if_neg test] at reload
  let v := put (put (put u 16 left) 14 (n-min 5 n)) 16 (left-u 5)
  refine ⟨v,rfl,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [v,put,free,↓reduceIte]
  apply reload.then_segment verifier_image (k := 4) (by decide)
  rw [code.commit]
  simp only [put,show (13 : Nat) ≠ 16 by decide,show (14 : Nat) ≠ 16 by decide,
    show (17 : Nat) ≠ 16 by decide,show (5 : Nat) ≠ 16 by decide,↓reduceIte]
  rw [count,chunk,addr,Block.wordDifference (Nat.min_le_right _ _) len,
    Block.wordDifference (by omega) small,
    show rv.low (left-u 5) = left-u 5 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  by_cases more : 5 < n
  · rw [if_pos more,if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg more,if_neg (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
