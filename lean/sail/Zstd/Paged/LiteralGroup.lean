import Zstd.Paged.LiteralSymbol
import Zstd.Huffman.EmitGroup

/-! Iterate to the exclusive pointer in t0, using the same pending
    scalar read as the standalone emitter. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Emit (CodeTable OutputSpan Appended codeIndex pending)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

private theorem symbols (n : Nat) (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (if n = 0 then ZstdPC.emit+178 else ZstdPC.emit+163) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (span : OutputSpan domain (u 18) work (u 10) n)
    (count : u 5 = u 10+n)
    (current : u 15 = slli (Zstd.look input left) used) (debit : u 17 = used)
    (bits : u 24 = 64) (offset : u 25 = 4096) (room : used+11*n ≤ 55) :
    ∃ k v a output, v 10 = u 10+n ∧ v 17 ≤ used+11*n ∧
      (∀ i, i ∉ [6,7,10,15,17,28] → v i = u i) ∧
      (∀ i, i < u 10 ∨ u 10+n ≤ i → a i = m i) ∧
      Appended old output a (u 10) n ∧
      pending lookup log input left used old n =
        (if v 17 ≤ left then some (left-v 17,output) else none) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+178) v a := by
  induction n generalizing u m used old fuel with
  | zero =>
    refine ⟨fuel,u,m,old,rfl,by omega,fun _ _ => rfl,fun _ _ => rfl,
      ⟨rfl,by simp,by simp⟩,?_,hit⟩
    simp [pending,Zstd.scalar,debit]
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have := span.fits
    have := span.away
    have := span.separate
    obtain ⟨c,v,picked,width,word,ptr,consumed,same,next⟩ :=
      symbol hit table count (by omega) current debit bits offset (by omega)
    let after := storeLE m 1 (u 10) c.symbol.toNat
    have kept (i : Nat) (away : i ≠ u 10) : after i = m i :=
      store_outside _ _ _ _ _ (by omega)
    have rows : CodeTable domain after (v 18) work lookup log := by
      rw [same 18 (by decide)]
      exact table.same (fun i lo hi => kept i (by omega)) (fun i lo hi => kept i (by omega))
    have dest : OutputSpan domain (v 18) work (v 10) n := by
      rw [same 18 (by decide),ptr]
      exact span.slice 1 n (by omega)
    obtain ⟨k,w,a,out,target,bound,unchanged,outside,written,model,path⟩ :=
      ih (old.push c.symbol) next rows dest (by rw [same 5 (by decide)]; omega)
        word consumed ((same 24 (by decide)).trans bits) ((same 25 (by decide)).trans offset)
        (by omega)
    rw [ptr] at outside target written
    have byte : a (u 10) = c.symbol := by
      rw [outside _ (by omega)]
      simp [storeLE]
    refine ⟨k,w,a,out,by omega,by omega,fun i hi => (unchanged i hi).trans (same i hi),
      fun i hi => (outside i (by omega)).trans (kept i (by omega)),
      Appended.cons byte written,?_,path⟩
    rw [pending.step old n table.short (by omega) width picked,model]

theorem group (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+163) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (span : OutputSpan domain (u 18) work (u 10) n) (live : 0 < n) (cap : n ≤ 5)
    (count : u 5 = u 10+n) (current : u 15 = Block.window input left 0)
    (debit : u 17 = 0) (bits : u 24 = 64) (offset : u 25 = 4096) :
    ∃ k v a output, v 10 = u 10+n ∧ v 17 ≤ 11*n ∧
      (∀ i, i ∉ [6,7,10,15,17,28] → v i = u i) ∧
      (∀ i, i < u 10 ∨ u 10+n ≤ i → a i = m i) ∧
      Appended old output a (u 10) n ∧
      Zstd.scalar lookup log input left old n =
        (if v 17 ≤ left then some (left-v 17,output) else none) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+178) v a := by
  have entry : Link.AtPC Verifier.text domain s fuel
      (if n = 0 then ZstdPC.emit+178 else ZstdPC.emit+163) u m := by rw [if_neg (by omega)]; exact hit
  have word : u 15 = slli (Zstd.look input left) 0 := current
  simpa only [Nat.zero_add,pending,if_pos (Nat.zero_le left),Nat.sub_zero] using
    symbols n old entry table span count word debit bits offset (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
