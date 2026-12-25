import SourceRingRow

/-! Follow the common slot computation to the length representation.
  Retain the physical index for a separate length-table lookup. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {width : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
variable {b : ReleaseDirectory.Bank} {row index : Nat}

structure Located (v w : Registers) (row lengths stride index p : Nat) : Prop where
  saved : Preserved v w
  strideEq : w 10 = stride
  pointer : w 11 = p
  physical : w 12 = index
  dest : w 13 = v 12
  descriptor : w 14 = row
  table : w 15 = lengths

private theorem metaSaved (op : Alu) (w : Registers) (offset first capacity stride : Nat) :
    Preserved w (metaRegs op w offset first capacity stride) :=
  (((Preserved.put_reg _ 16 _ rfl).trans (.put_reg _ 17 _ rfl)).trans
    (.put_reg _ 5 _ rfl)).trans (.put_reg _ 10 _ rfl)

private theorem ringSaved (op : Alu) (w : Registers) : Preserved w (ringRegs op w) := by
  unfold ringRegs
  iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem slotSaved (op : Alu) (w : Registers) : Preserved w (slotRegs op w) := by
  unfold slotRegs
  iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem rowValues (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank) (first : Nat) :
    let t := ringRegs op (metaRegs op w b.offset first b.capacity b.stride)
    let u := slotRegs op t
    Preserved w u ∧ u 10 = b.stride ∧ u 12 = t 12 ∧ u 13 = w 13 ∧ u 14 = w 14 ∧ u 15 = w 15 :=
  ⟨((metaSaved op w _ _ _ _).trans (ringSaved op _)).trans (slotSaved op _),
    rfl, rfl, rfl, rfl, rfl⟩

private theorem calculation (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank) (first : Nat) :
    let t := ringRegs op (metaRegs op w b.offset first b.capacity b.stride)
    t 12 = wrapped op first (w 11) b.capacity ∧ t 16 = op.plus (w 12) b.offset ∧
    slotRegs op t 11 =
      op.plus (t 16) (op.right (op.left (op.mul (t 12) b.stride) 32) 32) :=
  ⟨rfl, rfl, rfl⟩

theorem Lookup.located (fields : Lookup v w row arena lengths forward)
    (data : Row domain m row arena b first count) (live : forward < count) :
    let i := Deque.index first forward b.capacity
    let t := ringRegs rv (metaRegs rv w b.offset first b.capacity b.stride)
    Located v (slotRegs rv t) row lengths b.stride i (slotPtr arena b i) := by
  have valid := Nat.lt_of_lt_of_le live data.live
  have pos := wrapped.small data.cursor valid
  obtain ⟨small, bound⟩ := data.slot pos
  obtain ⟨i, base, pointer⟩ := calculation rv w b first
  rw [fields.index, wrapped.index data.cursor (Nat.le_of_lt valid) data.small] at i
  rw [fields.base, show rv.plus arena b.offset = arena+b.offset from Nat.mod_eq_of_lt data.base] at base
  rw [base, i, slotOffset _ _ small] at pointer
  obtain ⟨saved, stride, physical, dest, descriptor, table⟩ := rowValues rv w b first
  exact ⟨fields.saved.trans saved, stride, pointer.trans (Nat.mod_eq_of_lt bound),
    physical.trans i, dest.trans fields.dest, descriptor.trans fields.descriptor,
    table.trans fields.table⟩

theorem SlotCode.locate (code : SlotCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+93) w m)
    (fields : Lookup v w row arena lengths forward)
    (data : Row domain m row arena b first count) (live : forward < count) :
    let i := Deque.index first forward b.capacity
    ∃ t, Located v t row lengths b.stride i (slotPtr arena b i) ∧
      Link.AtPC text domain s (fuel+4+6+5)
        (if lengths = 0 then source+143 else source+108) t m := by
  have loaded := code.load image hit fields data
  have indexed := loaded.then_tail image (by decide) (code.ring rv _)
  have placed := fields.located data live
  refine ⟨_, placed, ?_⟩
  have step := code.slot rv (ringRegs rv (metaRegs rv w b.offset first b.capacity b.stride))
  dsimp only at step
  rw [placed.table] at step
  split <;> rename_i test
  · rw [if_pos test] at step
    exact indexed.then_tail image (by decide) step
  rw [if_neg test] at step
  exact indexed.then_tail image (by decide) step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
