import BatchPeekEntry

/-! The age has already been converted to a forward index. Load the
    row dimensions and resolve its ring slot before reading the length. -/
namespace RegScript.RV64.SailProof.Batch.Peek

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {l : Site} {pc d index desc helper fuel row lengths arena first count f : Nat}
  {b : ReleaseDirectory.Bank}

private def rowFields (alu : Alu) (w : Registers) (b : ReleaseDirectory.Bank) (first : Nat) :=
  put (put (put (put w 14 b.offset) 17 (alu.signed 32 first)) 5 (alu.signed 32 b.capacity)) 10 b.stride

private theorem located (alu : Alu) (w : Registers) (b : ReleaseDirectory.Bank) (first : Nat) :
    let t := location alu (rowFields alu w b first)
    t 14 = SourceOp.wrapped alu first (w 12) b.capacity ∧
    t 12 = alu.plus (alu.plus (w 16) b.offset)
      (alu.right (alu.left (alu.mul (t 14) b.stride) 32) 32) := ⟨rfl,rfl⟩

private theorem Lookup.fieldsAt (code : Lookup (loadLinked text 0) helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+13) w m)
    (addr : w 11 = row) (data : SourceOp.Row domain m row arena b first count) :
    Link.AtPC text domain s (fuel+4) (helper+17) (rowFields rv w b first) m := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.fields, addr, show rv.plus row 0 = row from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 8 = row+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 4 = row+4 from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 20 = row+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i lo (by omega)) data.offset ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.start ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.capacity ?_
  exact Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.stride
    (Link.Reaches.tail _ _ _ _)

theorem Code.locate (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+13) w m)
    (args : Address domain v w pc l m d index desc row arena lengths f)
    (data : SourceOp.Row domain m row arena b first count) (inside : f < count) :
    let j := Deque.index first f b.capacity
    ∃ t, Live domain v t pc l m d index desc ∧ t 11 = row ∧ t 15 = lengths ∧ t 14 = j ∧
      t 10 = b.stride ∧ t 12 = SourceOp.slotPtr arena b j ∧
      Link.AtPC text domain s (fuel+4+11) (if lengths = 0 then helper+35 else helper+28) t m := by
  have live (alu : Alu) : Live domain v (location alu (rowFields alu w b first)) pc l m d index desc := by
    unfold location rowFields
    iterate 14 refine Live.temp ?_ _ _ (by decide)
    exact args.toLive
  have valid := Nat.lt_of_lt_of_le inside data.live
  obtain ⟨small, limit⟩ := data.slot (SourceOp.wrapped.small data.cursor valid)
  obtain ⟨idx, ptr⟩ := located rv w b first
  rw [args.forward, SourceOp.wrapped.index data.cursor (Nat.le_of_lt valid) data.small] at idx
  rw [idx, args.storage, show rv.plus arena b.offset = arena+b.offset from Nat.mod_eq_of_lt data.base,
    SourceOp.slotOffset _ _ small] at ptr
  refine ⟨_, live rv, args.bank, args.table, idx, rfl, ptr.trans (Nat.mod_eq_of_lt limit), ?_⟩
  have h := code.toLookup.fieldsAt image hit args.bank data
  apply h.then_segment image (by decide)
  rw [code.slot]
  dsimp only
  rw [show location rv (rowFields rv w b first) 15 = lengths from args.table]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch.Peek
