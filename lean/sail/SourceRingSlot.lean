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
variable {b : ReleaseDirectory.Bank} {row index : Nat} {loop : Bool}

structure Located (loop : Bool) (v w : Registers) (row lengths stride index p : Nat) : Prop where
  saved : Preserved v w
  strideEq : w 10 = stride
  pointer : w 11 = p
  physical : w (if loop then 14 else 15) = index
  dest : w 13 = v 12
  descriptor : w 12 = row
  table : w (if loop then 15 else 14) = lengths

private theorem preserve (loop : Bool) (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (first : Nat) :
    Preserved w (slotRegs loop op
      (ringRegs loop op (metaRegs loop op w b.offset first b.capacity b.stride))) := by
  cases loop <;> unfold slotRegs ringRegs metaRegs <;>
    (iterate 13 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
     exact .put_reg _ _ _ rfl)

private theorem rowValues (loop : Bool) (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (first : Nat) :
    let t := ringRegs loop op (metaRegs loop op w b.offset first b.capacity b.stride)
    let u := slotRegs loop op t
    u 10 = b.stride ∧ u (if loop then 14 else 15) = t (if loop then 14 else 15) ∧
      u 13 = w 13 ∧ u 12 = w 12 ∧
      u (if loop then 15 else 14) = w (if loop then 15 else 14) := by
  cases loop <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem calculation (loop : Bool) (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (first : Nat) :
    let t := ringRegs loop op (metaRegs loop op w b.offset first b.capacity b.stride)
    let idx := if loop then 14 else 15
    let arena := if loop then 11 else 16
    t idx = wrapped op first (w (if loop then 14 else 11)) b.capacity ∧
    t arena = op.plus (w arena) b.offset ∧
    slotRegs loop op t 11 =
      op.plus (t arena) (op.right (op.left (op.mul (t idx) b.stride) 32) 32) := by
  cases loop <;> exact ⟨rfl,rfl,rfl⟩

theorem Lookup.located (fields : Lookup loop v w row arena lengths forward)
    (data : Row domain m row arena b first count) (live : forward < count) :
    let i := Deque.index first forward b.capacity
    let t := ringRegs loop rv (metaRegs loop rv w b.offset first b.capacity b.stride)
    Located loop v (slotRegs loop rv t) row lengths b.stride i (slotPtr arena b i) := by
  have valid := Nat.lt_of_lt_of_le live data.live
  have pos := wrapped.small data.cursor valid
  obtain ⟨small, bound⟩ := data.slot pos
  obtain ⟨i, base, pointer⟩ := calculation loop rv w b first
  rw [fields.index, wrapped.index data.cursor (Nat.le_of_lt valid) data.small] at i
  rw [fields.base, show rv.plus arena b.offset = arena+b.offset from Nat.mod_eq_of_lt data.base] at base
  rw [base, i, slotOffset _ _ small] at pointer
  obtain ⟨stride, physical, dest, descriptor, table⟩ := rowValues loop rv w b first
  exact ⟨fields.saved.trans (preserve loop rv w b first), stride, pointer.trans (Nat.mod_eq_of_lt bound),
    physical.trans i, dest.trans fields.dest, descriptor.trans fields.descriptor,
    table.trans fields.table⟩

theorem SlotCode.locate (code : SlotCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+rowStart loop) w m)
    (fields : Lookup loop v w row arena lengths forward)
    (data : Row domain m row arena b first count) (live : forward < count) :
    let i := Deque.index first forward b.capacity
    ∃ t, Located loop v t row lengths b.stride i (slotPtr arena b i) ∧
      Link.AtPC text domain s (fuel+4+6+5)
        (if lengths = 0 then source+160 else source+rowStart loop+15) t m := by
  have loaded := code.load image hit fields data
  have indexed := loaded.then_tail image (by decide) (code.ring loop rv _)
  have placed := fields.located data live
  refine ⟨_, placed, ?_⟩
  have step := code.slot loop rv (ringRegs loop rv (metaRegs loop rv w b.offset first b.capacity b.stride))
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
