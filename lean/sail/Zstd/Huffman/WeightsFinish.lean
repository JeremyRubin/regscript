import Zstd.Huffman.WeightsEmit
import Zstd.Huffman.WeightsFinal
import Zstd.Huffman.WeightsFinishVerifier

/-! The pending FSE symbol is read before clearing the table.
    Restore the block arguments and rejoin the histogram loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {w t u v : Registers} {a m b : RAM} {input : ByteArray}
  {table : Zstd.Table} {s : Cpu} {left first second n fuel : Nat} {e : Zstd.Entry}
  {done : List Nat}

private theorem endFields (op : Alu) (u : Registers) (x frame limit : Nat) :
    let r := terminal op u x
    let v := restored op r frame limit
    r 2 = u 2 ∧ r 28 = u 28 ∧ r 10 = x ∧ v 10 = frame ∧
    v 13 = op.plus (u 26) 0 ∧ v 14 = limit ∧
    v 11 = op.plus (u 11) 2 ∧ v 15 = op.right (op.left (op.plus (u 11) 2) 32) 32 ∧
    (∀ i, Live i → v i = u i) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i live
  simp [Live] at live
  simp only [restored,terminal,put,live,↓reduceIte]

private theorem FinishCode.readOther {text : List Nat} {d : Zstd.Entry}
    (code : FinishCode (loadLinked text 0) ZstdPC.block) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+729) u m)
    (h : Layout domain w t a input table) (regs : Read w t u input left second n e)
    (rows : Build.TableAt (sp w+472) m table) (idx : second < 2^table.log)
    (found : table.entries[second]? = some d) :
    Link.AtPC text domain s (fuel+7) (ZstdPC.block+736) (terminal rv u d.symbol) m := by
  have := h.capacity
  have := h.block.top
  have := h.block.fits 2
  have value := (rows.2 second d found).2.1
  apply hit.then_segment image (by decide)
  rw [code.other,regs.stack,regs.secondIdx,
    show rv.plus (sp w) 472 = sp w+472 from Nat.mod_eq_of_lt (by omega),
    row.eq _ _ (by omega) (by omega),
    show rv.plus (sp w+472+4*second) 2 = sp w+472+4*second+2 from
      Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => h.block.mapped i (by omega) (by omega))
    value (Link.Reaches.tail _ _ _ _)

private theorem FinishCode.clearBins {text : List Nat}
    (code : FinishCode (loadLinked text 0) ZstdPC.block) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+736) v m) (stack : v 2 = u 2)
    (top : u 2+520 < 2^64) :
    Link.AtPC text domain s (fuel+6) (ZstdPC.block+742) v (Histogram.cleared u m) := by
  have addr (x : Nat) (bound : x ≤ 512) : rv.plus (u 2) x = u 2+x :=
    Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.clear,stack,addr 504 (by decide),addr 512 (by decide),addr 472 (by decide),
    addr 480 (by decide),addr 488 (by decide),addr 496 (by decide)]
  iterate 6 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

private theorem FinishCode.storeLast {text : List Nat} {x : Nat}
    (code : FinishCode (loadLinked text 0) ZstdPC.block) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+742) v (Histogram.cleared u m))
    (h : Layout domain w t a input table) (written : Written w a m done)
    (space : u 2 = sp w) (stack : v 2 = u 2) (symbol : v 10 = x) (small : x < 12)
    (addr : v 28 = sp w+212+n) (count : done.length = n+1) (room : n < 254) :
    Link.AtPC text domain s (fuel+6) (ZstdPC.block+309) (restored rv v (t 10) (t 14))
      (finalRAM u m done.length x) := by
  have := h.block.top
  have := h.block.fits 2
  have slot : rv.plus (v 28) 1 = u 2+212+done.length := by
    rw [addr,space,count,← Nat.add_assoc (sp w+212) n 1]
    exact Nat.mod_eq_of_lt (by omega)
  let b := finalRAM u m done.length x
  have frame : readLE b 8 (sp w+80) = t 10 :=
    (read_same _ _ (fun i lo hi => finalRAM.keep written space i (by omega) (by omega))).trans h.frame
  have limit : readLE b 8 (sp w+88) = t 14 :=
    (read_same _ _ (fun i lo hi => finalRAM.keep written space i (by omega) (by omega))).trans h.limit
  apply hit.then_segment image (by decide)
  rw [code.finish,slot,symbol,show rv.byte x = x from Nat.mod_eq_of_lt (by omega),
    stack.trans space,show rv.plus (sp w) 80 = sp w+80 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (sp w) 88 = sp w+88 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (fun i lo hi => h.block.mapped i (by omega) (by omega)) frame ?_
  exact Link.Reaches.load (fun i lo hi => h.block.mapped i (by omega) (by omega)) limit
    (Link.Reaches.tail _ _ _ _)

private theorem narrowCount (x : Nat) (bound : x < 254) :
    rv.right (rv.left (rv.plus x 2) 32) 32 = x+2 := by
  rw [show rv.plus x 2 = x+2 from Nat.mod_eq_of_lt (by omega)]
  change slli (x+2) 32 >>> 32 = _
  rw [slli,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem finish {d : Zstd.Entry}
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+729) u m)
    (h : Layout domain w t a input table) (regs : Read w t u input left second n e)
    (written : Written w a m done) (count : done.length = n+1) (room : n < 254)
    (idx : second < 2^table.log) (found : table.entries[second]? = some d)
    (small : d.symbol < 12) :
    Result domain w t a s (some (done ++ [d.symbol])) := by
  have := h.block.top
  have := h.block.fits 2
  have := regs.stack
  have code : FinishCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_huffman_weights_finish
  have rows := written.tableAt (by omega) h.rows
  have read := code.readOther verifier_image hit h regs rows idx found
  obtain ⟨stack,addr,sym,frame,out,limit,length,sz,keep⟩ := endFields rv u d.symbol (t 10) (t 14)
  have clear := code.clearBins verifier_image read stack (by omega)
  have back := code.storeLast verifier_image clear h written regs.stack stack sym small
    (addr.trans regs.address) count room
  have saved := regs.toSaved.keep keep
  have len : (done ++ [d.symbol]).length = n+2 := by simp [count]
  rw [regs.out,show rv.plus (t 13) 0 = t 13 from Nat.mod_eq_of_lt h.out] at out
  rw [regs.index,narrowCount _ room] at sz
  rw [regs.index,show rv.plus n 2 = n+2 from Nat.mod_eq_of_lt (by omega)] at length
  refine ⟨_,_,_,⟨saved,frame,out,limit,length.trans len.symm,?_,?_,?_⟩,back⟩
  · have := saved.stack
    refine ⟨sz.trans len.symm,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · exact fun i lo hi => h.block.mapped i (by omega) (by omega)
    · exact fun i lo hi => h.block.mapped i (by omega) (by omega)
    · rw [saved.stack]; exact finalRAM.data written regs.stack (by omega) small
    · rw [saved.same 21 (by unfold Live; decide) (by decide),
        saved.same 23 (by unfold Live; decide) (by decide)]
      exact h.enough
    · rw [saved.same 22 (by unfold Live; decide) (by decide),
        saved.same 23 (by unfold Live; decide) (by decide)]
      exact Nat.lt_of_le_of_lt h.stop h.block.range
    rw [saved.same 20 (by unfold Live; decide) (by decide)]
    exact h.work
  · intro i ok
    unfold Histogram.slot
    rw [saved.stack,← regs.stack]
    exact finalRAM.bins (by omega) i ok
  intro i weights bins
  rw [List.length_append,List.length_singleton] at weights
  exact finalRAM.keep written regs.stack i weights bins

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
