import Zstd.Huffman.InlineSymbol
import Zstd.Huffman.EmitGroup

/-! Iterate to the exclusive pointer in t1, using the same pending
    scalar read as the standalone emitter. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

private theorem symbols (n : Nat) (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (if n = 0 then ZstdPC.block+1337 else ZstdPC.block+1322) u m)
    (table : CodeTable domain m (u 15) work lookup log)
    (span : OutputSpan domain (u 15) work (u 11) n)
    (count : u 6 = u 11+n)
    (current : u 16 = slli (Zstd.look input left) used) (debit : u 5 = used)
    (bits : u 25 = 64) (offset : u 20 = 4096) (room : used+11*n ≤ 55) :
    ∃ k v a output, v 11 = u 11+n ∧ v 5 ≤ used+11*n ∧
      (∀ i, i ∉ [5,7,11,16,28,29] → v i = u i) ∧
      (∀ i, i < u 11 ∨ u 11+n ≤ i → a i = m i) ∧
      Appended old output a (u 11) n ∧
      pending lookup log input left used old n =
        (if v 5 ≤ left then some (left-v 5,output) else none) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1337) v a := by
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
    let after := storeLE m 1 (u 11) c.symbol.toNat
    have kept (i : Nat) (away : i ≠ u 11) : after i = m i :=
      store_outside _ _ _ _ _ (by omega)
    have rows : CodeTable domain after (v 15) work lookup log := by
      rw [same 15 (by decide)]
      exact table.same (fun i lo hi => kept i (by omega)) (fun i lo hi => kept i (by omega))
    have dest : OutputSpan domain (v 15) work (v 11) n := by
      rw [same 15 (by decide),ptr]
      exact span.slice 1 n (by omega)
    obtain ⟨k,w,a,out,target,bound,unchanged,outside,written,model,path⟩ :=
      ih (old.push c.symbol) next rows dest (by rw [same 6 (by decide)]; omega)
        word consumed ((same 25 (by decide)).trans bits) ((same 20 (by decide)).trans offset)
        (by omega)
    rw [ptr] at outside target written
    have byte : a (u 11) = c.symbol := by
      rw [outside _ (by omega)]
      simp [storeLE]
    refine ⟨k,w,a,out,by omega,by omega,fun i hi => (unchanged i hi).trans (same i hi),
      fun i hi => (outside i (by omega)).trans (kept i (by omega)),
      Appended.cons byte written,?_,path⟩
    rw [pending.step old n table.short (by omega) width picked,model]

theorem group (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1322) u m)
    (table : CodeTable domain m (u 15) work lookup log)
    (span : OutputSpan domain (u 15) work (u 11) n) (live : 0 < n) (cap : n ≤ 5)
    (count : u 6 = u 11+n) (current : u 16 = Block.window input left 0)
    (debit : u 5 = 0) (bits : u 25 = 64) (offset : u 20 = 4096) :
    ∃ k v a output, v 11 = u 11+n ∧ v 5 ≤ 11*n ∧
      (∀ i, i ∉ [5,7,11,16,28,29] → v i = u i) ∧
      (∀ i, i < u 11 ∨ u 11+n ≤ i → a i = m i) ∧
      Appended old output a (u 11) n ∧
      Zstd.scalar lookup log input left old n =
        (if v 5 ≤ left then some (left-v 5,output) else none) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.block+1337) v a := by
  have entry : Link.AtPC Verifier.text domain s fuel
      (if n = 0 then ZstdPC.block+1337 else ZstdPC.block+1322) u m := by rw [if_neg (by omega)]; exact hit
  have word : u 16 = slli (Zstd.look input left) 0 := current
  simpa only [Nat.zero_add,pending,if_pos (Nat.zero_le left),Nat.sub_zero] using
    symbols n old entry table span count word debit bits offset (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
