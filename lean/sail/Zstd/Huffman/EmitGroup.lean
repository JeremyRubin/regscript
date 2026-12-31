import Zstd.Huffman.EmitSymbol
import Zstd.Sequence.StatesBits

/-! Delay the debit until the whole group has run. An overdrawn
    prefix can never become a successful scalar decode. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

def pending (lookup : Nat → Option Zstd.Code) (log : Nat) (input : ByteArray)
    (left used : Nat) (old : ByteArray) (n : Nat) :=
  if used ≤ left then Zstd.scalar lookup log input (left-used) old n else none

theorem pending.step {c : Zstd.Code} (old : ByteArray) (n : Nat)
    (short : log ≤ 11) (room : used+11 ≤ 55) (width : c.bits.toNat ≤ 11)
    (picked : lookup (codeIndex (Zstd.look input left) used log) = some c) :
    pending lookup log input left used old (n+1) =
      pending lookup log input left (used+c.bits.toNat) (old.push c.symbol) n := by
  unfold pending
  by_cases valid : used ≤ left
  · have index : codeIndex (Zstd.look input left) used log =
        Zstd.lookField (Zstd.look input left) used log := by
      change (_ >>> _) = ((_ >>> 1) >>> (63-log))
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul,← Nat.pow_add,show 1+(63-log) = 64-log by omega]
      rfl
    rw [index,Zstd.lookField_padded _ _ _ _ (by omega) valid] at picked
    rw [if_pos valid,Zstd.scalar]
    erw [picked]
    simp [width,Nat.sub_sub,show c.bits.toNat ≤ left-used ↔ used+c.bits.toNat ≤ left by omega]
  rw [if_neg valid,if_neg (by omega)]

private theorem symbols (n : Nat) (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (if n = 0 then ZstdPC.emit+329 else ZstdPC.emit+314) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (span : OutputSpan domain (u 18) work (u 10) n)
    (count : u 28 = u 10+n)
    (current : u 5 = slli (Zstd.look input left) used) (debit : u 7 = used)
    (bits : u 12 = 64) (offset : u 13 = 4096) (room : used+11*n ≤ 55) :
    ∃ k v a output, v 10 = u 10+n ∧ v 7 ≤ used+11*n ∧
      (∀ i, i ∉ [5,7,10,29,30,31] → v i = u i) ∧
      (∀ i, i < u 10 ∨ u 10+n ≤ i → a i = m i) ∧
      Appended old output a (u 10) n ∧
      pending lookup log input left used old n =
        (if v 7 ≤ left then some (left-v 7,output) else none) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+329) v a := by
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
      ih (old.push c.symbol) next rows dest (by rw [same 28 (by decide)]; omega)
        word consumed ((same 12 (by decide)).trans bits) ((same 13 (by decide)).trans offset)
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
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+314) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (span : OutputSpan domain (u 18) work (u 10) n) (live : 0 < n) (cap : n ≤ 5)
    (count : u 28 = u 10+n) (current : u 5 = Block.window input left 0)
    (debit : u 7 = 0) (bits : u 12 = 64) (offset : u 13 = 4096) :
    ∃ k v a output, v 10 = u 10+n ∧ v 7 ≤ 11*n ∧
      (∀ i, i ∉ [5,7,10,29,30,31] → v i = u i) ∧
      (∀ i, i < u 10 ∨ u 10+n ≤ i → a i = m i) ∧
      Appended old output a (u 10) n ∧
      Zstd.scalar lookup log input left old n =
        (if v 7 ≤ left then some (left-v 7,output) else none) ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+329) v a := by
  have entry : Link.AtPC Verifier.text domain s fuel
      (if n = 0 then ZstdPC.emit+329 else ZstdPC.emit+314) u m := by rw [if_neg (by omega)]; exact hit
  have word : u 5 = slli (Zstd.look input left) 0 := current
  simpa only [Nat.zero_add,pending,if_pos (Nat.zero_le left),Nat.sub_zero] using
    symbols n old entry table span count word debit bits offset (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
