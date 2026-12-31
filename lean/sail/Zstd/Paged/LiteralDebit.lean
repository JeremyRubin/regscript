import VerifierFetch
import Zstd.Paged.LiteralChunkVerifier
import Zstd.Sequence.StatesBits

/-! After writing a group the machine reloads its stream's budget.
    A successful debit commits one uint32. Failure skips the store. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {work frame dst log n left used fuel : Nat}

theorem debit (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+178) u m)
    (fits : u 13+28 ≤ 2^64) (slot : Mapped domain 4 (u 13+24))
    (value : readLE m 4 (u 13+24) = left) (small : left < 2^31)
    (count : u 14 = n) (chunk : u 16 = min 5 n) (len : n < 2^31) :
    if left < u 17 then
      Link.AtPC Verifier.text domain s (fuel+2) (ZstdPC.emit+347) (put u 15 left) m
    else ∃ v, v 15 = left-u 17 ∧ v 14 = n-min 5 n ∧
      (∀ i, i ∉ [14,15] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+6)
        (if 5 < n then ZstdPC.emit+112 else ZstdPC.emit+184) v (storeLE m 4 (u 13+24) (left-u 17)) := by
  have code : DebitCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_debit
  have addr : rv.plus (u 13) 24 = u 13+24 := Nat.mod_eq_of_lt (by omega)
  have reload : Link.AtPC Verifier.text domain s (fuel+2)
      (if left < u 17 then ZstdPC.emit+347 else ZstdPC.emit+180) (put u 15 left) m := by
    apply hit.then_segment verifier_image (by decide)
    rw [code.reload,addr]
    refine Link.Reaches.load slot value ?_
    rw [show rv.signed 32 left = left from if_pos small]
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i test
  · rw [if_pos test] at reload
    exact reload
  rw [if_neg test] at reload
  let v := put (put (put u 15 left) 14 (n-min 5 n)) 15 (left-u 17)
  refine ⟨v,rfl,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [v,put,free,↓reduceIte]
  apply reload.then_segment verifier_image (k := 4) (by decide)
  rw [code.commit]
  simp only [put,show (13 : Nat) ≠ 15 by decide,show (14 : Nat) ≠ 15 by decide,
    show (17 : Nat) ≠ 15 by decide,show (16 : Nat) ≠ 15 by decide,↓reduceIte]
  rw [count,chunk,addr,Block.wordDifference (Nat.min_le_right _ _) len,
    Block.wordDifference (by omega) small,
    show rv.low (left-u 17) = left-u 17 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  by_cases more : 5 < n
  · rw [if_pos more,if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg more,if_neg (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
