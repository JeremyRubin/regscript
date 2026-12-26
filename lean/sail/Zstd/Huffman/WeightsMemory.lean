import Zstd.Huffman.WeightsState

/-! Weight writes progress through a single array. They cannot alias
    the reader's table, the two spill slots or any input byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {w t u v : Registers} {a m b : RAM} {input : ByteArray}
  {table : Zstd.Table} {s : Cpu} {left first second n fuel : Nat} {e : Zstd.Entry}
  {done : List Nat}

theorem Saved.keep (regs : Saved w t u) (keep : ∀ i, Live i → v i = u i) :
    Saved w t v := by
  refine ⟨⟨(keep 2 (by unfold Live; decide)).trans regs.stack,?_⟩,
    fun i hi ne => (keep i hi).trans (regs.same i hi ne),(keep 26 (by unfold Live; decide)).trans regs.out⟩
  intro i quiet other free
  refine (keep i ?_).trans (regs.kept i quiet other free)
  simp [volatile] at quiet
  simp [slots] at free
  simp [Live]
  omega

theorem Layout.sourceBounds (h : Layout domain w t a input table) :
    w 2 ≤ source t input ∧ w 11 ≤ source t input ∧
    source t input + input.size ≤ w 11+w 12 := by
  have := h.start
  have := h.short
  have := h.above
  have := h.stop
  have := h.enough
  unfold source
  omega

theorem Layout.sourceMapped (h : Layout domain w t a input table) :
    Mapped domain input.size (source t input) := by
  have := h.sourceBounds
  exact fun i lo hi => h.block.source i (by omega) (by omega)

theorem Layout.capacity (h : Layout domain w t a input table) : 2^table.log ≤ 64 :=
  Nat.pow_le_pow_right (by decide) h.depth

theorem Written.empty (w : Registers) (a : RAM) : Written w a a [] :=
  ⟨by simp,fun _ _ => rfl⟩

theorem Written.push (before : Written w a m done) (x : Nat) (bound : x < 256) :
    Written w a (storeLE m 1 (sp w+212+done.length) x) (done ++ [x]) := by
  constructor
  · intro i y value
    by_cases earlier : i < done.length
    · rw [List.getElem?_append_left earlier] at value
      rw [store_outside _ _ _ _ _ (by omega),before.data i y value]
    have inside := (List.getElem?_eq_some_iff.mp value).choose
    rw [List.length_append,List.length_singleton] at inside
    have eq : i = done.length := by omega
    subst i
    rw [List.getElem?_append_right (by omega),Nat.sub_self] at value
    have same : x = y := Option.some.inj value
    subst y
    have read := read_store m 1 (sp w+212+done.length) x bound
    simpa only [readLE,Nat.mul_zero,Nat.add_zero] using read
  intro i away
  rw [List.length_append,List.length_singleton] at away
  rw [store_outside _ _ _ _ _ (by omega),before.outside _ (by omega)]

theorem Written.tableAt (before : Written w a m done) (room : done.length ≤ 255)
    (rows : Build.TableAt (sp w+472) a table) : Build.TableAt (sp w+472) m table := by
  refine ⟨rows.1,?_⟩
  intro i entry found
  obtain ⟨base,symbol,bits⟩ := rows.2 i entry found
  exact ⟨(read_same _ _ (fun j lo _ => before.outside j (by omega))).trans base,
    (read_same _ _ (fun j lo _ => before.outside j (by omega))).trans symbol,
    (read_same _ _ (fun j lo _ => before.outside j (by omega))).trans bits⟩

theorem Written.bytes (before : Written w a m done) (room : done.length ≤ 255)
    (h : Layout domain w t a input table) :
    ∀ i, i < input.size → (m (source t input + i)).toNat = Zstd.byteAt input i := by
  have := h.sourceBounds
  have := h.block.top
  intro i hi
  rw [before.outside _ (by omega),h.bytes i hi]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
