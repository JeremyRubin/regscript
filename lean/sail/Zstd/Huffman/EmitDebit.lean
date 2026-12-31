import VerifierFetch
import Zstd.Huffman.EmitDebitVerifier
import Zstd.Sequence.StatesBits

/-! After writing a group the machine reloads its stream's budget.
    A successful debit commits one uint32. Failure skips the store. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}

  {work frame dst log n left used fuel : Nat}

theorem debit (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+329) u m)
    (fits : u 16+28 ≤ 2^64) (slot : Mapped domain 4 (u 16+24))
    (value : readLE m 4 (u 16+24) = left) (small : left < 2^31)
    (count : u 17 = n) (chunk : u 6 = min 5 n) (len : n < 2^31) :
    if left < u 7 then
      Link.AtPC Verifier.text domain s (fuel+2) (ZstdPC.emit+347) (put u 5 left) m
    else ∃ v, v 5 = left-u 7 ∧ v 17 = n-min 5 n ∧
      (∀ i, i ∉ [5,17] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+6)
        (if 5 < n then ZstdPC.emit+263 else ZstdPC.emit+335) v (storeLE m 4 (u 16+24) (left-u 7)) := by
  have code : DebitCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_debit
  have addr : rv.plus (u 16) 24 = u 16+24 := Nat.mod_eq_of_lt (by omega)
  have reload : Link.AtPC Verifier.text domain s (fuel+2)
      (if left < u 7 then ZstdPC.emit+347 else ZstdPC.emit+331) (put u 5 left) m := by
    apply hit.then_segment verifier_image (by decide)
    rw [code.reload,addr]
    refine Link.Reaches.load slot value ?_
    rw [show rv.signed 32 left = left from if_pos small]
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i test
  · rw [if_pos test] at reload
    exact reload
  rw [if_neg test] at reload
  let v := put (put (put u 5 left) 17 (n-min 5 n)) 5 (left-u 7)
  refine ⟨v,rfl,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [v,put,free,↓reduceIte]
  apply reload.then_segment verifier_image (k := 4) (by decide)
  rw [code.commit]
  simp only [put,show (16 : Nat) ≠ 5 by decide,show (17 : Nat) ≠ 5 by decide,
    show (6 : Nat) ≠ 5 by decide,show (7 : Nat) ≠ 5 by decide,↓reduceIte]
  rw [count,chunk,addr,Block.wordDifference (Nat.min_le_right _ _) len,
    Block.wordDifference (by omega) small,
    show rv.low (left-u 7) = left-u 7 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  by_cases more : 5 < n
  · rw [if_pos more,if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg more,if_neg (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
