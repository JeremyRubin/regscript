import Zstd.Huffman.WeightsMemory
import Zstd.Huffman.WeightsVerifier

/-! A row supplies the literal weight and its transition base and
    width. The tentative weight is written even on the final turn. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {w t u v : Registers} {a m b : RAM} {input : ByteArray}
  {table : Zstd.Table} {s : Cpu} {left first second n fuel : Nat} {e : Zstd.Entry}
  {done : List Nat}

theorem row.eq (base i : Nat) (small : i < 64) (fits : base+256 < 2^64) :
    row rv base i = base + 4 * i := by
  have scale : rv.right (rv.left i 32) 30 = 4 * i := by
    change ((i <<< 32) % 2^64) >>> 30 = _
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega
  rw [row,scale]
  exact Nat.mod_eq_of_lt (by omega)

private theorem emitFields (op : Alu) (u : Registers) (e : Zstd.Entry) :
    let r := loaded op u e.symbol e.bits e.base
    let v := emitted op r
    r 29 = e.symbol ∧ r 5 = u 5 ∧ r 7 = e.bits ∧
      v 6 = e.base ∧ v 7 = e.bits ∧ v 28 = op.plus (u 14) (u 11) ∧
      ∀ i, i ∉ [6,7,28,29] → v i = u i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i free
  simp at free
  simp only [emitted,loaded,put,free,↓reduceIte]

private theorem Common.emitKeep (regs : Common w t u input left second n)
    (keep : ∀ i, i ∉ [6,7,28,29] → v i = u i) :
    Common w t v input left second n := by
  refine ⟨regs.toSaved.keep ?_,(keep 10 (by decide)).trans regs.data,
    (keep 5 (by decide)).trans regs.remaining,(keep 16 (by decide)).trans regs.secondIdx,
    (keep 11 (by decide)).trans regs.index,(keep 12 (by decide)).trans regs.limit,
    (keep 13 (by decide)).trans regs.table,(keep 14 (by decide)).trans regs.dest,
    (keep 15 (by decide)).trans regs.cap,(keep 17 (by decide)).trans regs.step⟩
  intro i live
  apply keep
  simp [Live] at live
  simp [live]

theorem emit (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+704) u m)
    (h : Layout domain w t a input table) (regs : State w t u input left first second n)
    (rows : Build.TableAt (sp w+472) m table) (idx : first < 2^table.log)
    (found : table.entries[first]? = some e) (small : e.symbol < 12) (room : n < 254) :
    ∃ v, Read w t v input left second n e ∧ Link.AtPC Verifier.text domain s (fuel+9)
      (if left < e.bits then ZstdPC.block+729 else ZstdPC.block+713) v
      (storeLE m 1 (sp w+212+n) e.symbol) := by
  have := h.capacity
  have := h.block.top
  have := h.block.fits 2
  have code : EmitCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_huffman_weights_emit
  let r := loaded rv u e.symbol e.bits e.base
  have read : Link.AtPC Verifier.text domain s (fuel+6) (ZstdPC.block+710) r m := by
    obtain ⟨base,symbol,bits⟩ := rows.2 first e found
    let p := sp w+472+4*first
    have addr (k : Nat) (ok : k ≤ 3) : rv.plus p k = p+k :=
      Nat.mod_eq_of_lt (by unfold p; omega)
    apply hit.then_segment verifier_image (by decide)
    rw [code.fetch,regs.table,regs.current,row.eq _ _ (by omega) (by omega)]
    dsimp only
    rw [addr 2 (by decide),addr 3 (by decide),addr 0 (by decide)]
    refine Link.Reaches.load (fun i lo hi => h.block.mapped i (by omega) (by omega)) symbol ?_
    refine Link.Reaches.load (fun i lo hi => h.block.mapped i (by omega) (by omega)) bits ?_
    refine Link.Reaches.load (fun i lo hi => h.block.mapped i (by omega) (by omega)) base ?_
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨sym,count,width,base,step,addr,keep⟩ := emitFields rv u e
  rw [regs.dest,regs.index,show rv.plus (sp w+212) n = sp w+212+n from
    Nat.mod_eq_of_lt (by omega)] at addr
  refine ⟨_,⟨regs.toCommon.emitKeep keep,base,step,addr⟩,?_⟩
  apply read.then_segment verifier_image (k := 3) (by decide)
  rw [code.emit]
  dsimp only
  change r 5 = u 5 at count
  change r 7 = e.bits at width
  change r 29 = e.symbol at sym
  change emitted rv r 28 = sp w+212+n at addr
  rw [addr,count,regs.remaining,width,sym,
    show rv.plus (sp w+212+n) 0 = sp w+212+n from Nat.mod_eq_of_lt (by omega),
    show rv.byte e.symbol = e.symbol from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
