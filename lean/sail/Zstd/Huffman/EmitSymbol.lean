import VerifierFetch
import Zstd.Huffman.EmitState
import Zstd.Huffman.EmitVerifier

/-! The packed halfword supplies the output byte and the width.
    RV64 masks its shift operand to six bits, so the *whole* word
    acts as the width for every populated table entry. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

def codeIndex (word used log : Nat) := (slli word used) >>> (64-log)

theorem indexBound (word used : Nat) (small : log ≤ 11) :
    codeIndex word used log < 2^log := by
  rw [codeIndex,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem addressEq (table : CodeTable domain m (u 18) work lookup log)
    (current : u 5 = slli (Zstd.look input left) used)
    (bits : u 12 = 64) (offset : u 13 = 4096) :
    codeAddress rv u log work = work+5120+2*codeIndex (Zstd.look input left) used log := by
  have := table.short
  have := table.positive
  have := table.space
  have shift : rv.subWord 64 (rv.signed 32 log) % 64 = 64-log := by
    change subw 64 (sx 32 log) % 64 = _
    rw [sx,if_pos (by omega),subw,sx,if_pos (by omega)]
    omega
  have cap : codeIndex (Zstd.look input left) used log < 2048 :=
    Nat.lt_of_lt_of_le (indexBound _ _ table.short)
      (Nat.pow_le_pow_right (by decide) table.short)
  simp only [codeAddress,current,bits,offset,shift]
  change add (add (add work 4096)
    (slli (codeIndex (Zstd.look input left) used log) 1)) 1024 = _
  rw [slli,Nat.shiftLeft_eq]
  unfold add
  omega

theorem unpack (c : Zstd.Code) (width : c.bits.toNat ≤ 11) :
    let entry := c.symbol.toNat*256+c.bits.toNat
    rv.byte (rv.right entry 8) = c.symbol.toNat ∧
      rv.mask entry 255 = c.bits.toNat ∧ entry % 64 = c.bits.toNat := by
  intro entry
  have := c.symbol.toNat_lt
  change ((entry >>> 8) % 256 = _) ∧ (entry &&& 255 = _) ∧ _
  rw [Nat.shiftRight_eq_div_pow,show (255 : Nat) = 2^8-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold entry
  omega

private theorem stepFields (op : Alu) (u : Registers) (log work entry : Nat) :
    let v := decodeSymbol op u log work entry
    v 5 = op.left (u 5) (entry % 64) ∧ v 10 = op.plus (u 10) 1 ∧
    v 7 = op.addWord (u 7) (op.mask entry 255) ∧
    ∀ i, i ∉ [5,7,10,29,30,31] → v i = u i := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i stable
  simp at stable
  simp only [decodeSymbol,put,stable,↓reduceIte]

theorem symbol (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+314) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (count : u 28 = u 10+(n+1)) (fits : u 28 < 2^64)
    (current : u 5 = slli (Zstd.look input left) used) (debit : u 7 = used)
    (bits : u 12 = 64) (offset : u 13 = 4096) (room : used ≤ 55) :
    ∃ c v, lookup (codeIndex (Zstd.look input left) used log) = some c ∧ c.bits.toNat ≤ 11 ∧
      v 5 = slli (Zstd.look input left) (used+c.bits.toNat) ∧ v 10 = u 10+1 ∧
      v 7 = used+c.bits.toNat ∧ (∀ i, i ∉ [5,7,10,29,30,31] → v i = u i) ∧
      Link.AtPC Verifier.text domain s (fuel+15) (if n = 0 then ZstdPC.emit+329 else ZstdPC.emit+314) v
        (storeLE m 1 (u 10) c.symbol.toNat) := by
  have within := indexBound (Zstd.look input left) used table.short
  obtain ⟨c,get,width,row⟩ := table.codes _ within
  have short := Nat.le_trans width table.short
  obtain ⟨byte,mask,shift⟩ := unpack c short
  obtain ⟨word,ptr,used',same⟩ := stepFields rv u log work (c.symbol.toNat*256+c.bits.toNat)
  rw [current,shift] at word
  rw [debit,mask] at used'
  have next : rv.plus (u 10) 1 = u 10+1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨c,_,get,short,?_,ptr.trans next,?_,same,?_⟩
  · rw [word]
    change slli (slli _ _) _ = slli _ _
    rw [slli,slli,slli,Nat.shiftLeft_add,Nat.shiftLeft_eq _ c.bits.toNat,Nat.mod_mul_mod]
    rw [Nat.shiftLeft_eq _ c.bits.toNat]
  · rw [used']
    change addw used c.bits.toNat = _
    rw [addw,sx,if_pos (by omega)]
    omega
  have code : SymbolCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_symbol
  have := table.header
  apply hit.then_segment verifier_image (by decide)
  rw [code.symbol,show rv.plus (u 18) 8 = u 18+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 18) 0 = u 18 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 10) 0 = u 10 from Nat.mod_eq_of_lt (by omega),next,count]
  refine Link.Reaches.load (fun i lo hi => table.frameMap i (by omega) (by omega)) table.depth ?_
  refine Link.Reaches.load (fun i lo hi => table.frameMap i lo (by omega)) table.base ?_
  rw [addressEq table current bits offset]
  refine Link.Reaches.load (fun i lo hi => table.tableMap i (by omega) (by omega)) row ?_
  rw [byte]
  refine Link.Reaches.store rfl ?_
  by_cases last : n = 0
  · rw [if_pos last,if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg last,if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
