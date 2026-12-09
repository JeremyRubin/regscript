import RegScript.CSourceBaseValueRelease
import RegScript.CSourcePolicyAltPush

namespace RegScript.CSource.PolicyStack
open VM Native CellWrite MixedExec PolicyExec

/-- The free-list link occupies the old length word. A captured span
retains its extent and every still-owned value retains its bytes. -/
theorem release_eq (e : Env σ) (q : Dest.State σ) (id : UInt16) (model : Store)
    {free : List Nat} (valid : model.Valid (id.toNat :: free))
    (pool : (Dest.observe e.d e.layout q).cells.release id.toNat = model.cells)
    (main : (Dest.observe e.d e.layout q).mainIds = model.mainIds)
    (alt : (Dest.observe e.d e.layout q).altIds = model.altIds)
    (regs : (Dest.observe e.d e.layout q).registers = model.registers)
    (values : (Dest.observe e.d e.layout q).value = model.value) :
    let out := Dest.observe e.d e.layout (CellRelease.call q id)
    out.Valid (id.toNat :: free) ∧ ∀ vm, out.view vm = model.view vm := by
  dsimp only
  have pool' := (CellRelease.pool_eq e.d e.layout q id).trans pool
  have regs' := (CellRelease.regs_eq e.d e.layout q id).trans regs
  change (Dest.observe e.d e.layout (CellRelease.call q id)).mainIds = _ at main
  change (Dest.observe e.d e.layout (CellRelease.call q id)).altIds = _ at alt
  have distinct := (List.nodup_append.mp (valid.owners.partition.symm.nodup List.nodup_range)).2.2
  have same (i : Nat) (mem : i ∈ model.mainIds ++ model.altIds) :
      (Dest.observe e.d e.layout (CellRelease.call q id)).value i = model.value i := by
    rw [CellRelease.value_away _ _ _ _ _ (fun eq => distinct _ mem _ (.head _) eq), values]
  constructor
  · refine ⟨by simpa only [pool',main,alt] using valid.owners, ?_, regs' ▸ valid.named⟩
    intro i mem
    rw [main,alt] at mem
    rw [same i mem,pool']; exact valid.live i mem
  · intro vm
    simp only [Store.view,main,alt,regs',List.map_congr_left (fun i h => same i (List.mem_append_left _ h)),
      List.map_congr_left (fun i h => same i (List.mem_append_right _ h))]

theorem liveCell (e : Env σ) (q : Dest.State σ) {free : List Nat}
    (owns : (Dest.observe e.d e.layout q).Valid free) (res : Dest.Resident e.layout q.memory)
    (id : UInt16) (mem : id.toNat ∈ (Dest.observe e.d e.layout q).mainIds ++ (Dest.observe e.d e.layout q).altIds) :
    ∃ v, Operand.readCell e.fetch e.layout q.memory (15+id.toNat) = some v ∧ v.valid q.memory ∧
      v.bytes q.memory = (Dest.observe e.d e.layout q).value id.toNat ∧
      (q.memory.length (15+id.toNat)).toNat = borrowLen v ∧ borrowLen v ≤ 520 := by
  have bound := owns.owners.partition.subset (List.mem_append_left free mem)
  have lt := Nat.lt_of_lt_of_le (List.mem_range.mp bound) owns.owners.capacity
  have len := owns.live _ mem
  obtain ⟨v,read,good,bytes⟩ := Operand.readCell_eq e.fetch e.d e.layout q.memory _ res (by
    change 15+id.toNat < 1015; omega) (by rw [res.width]; exact Nat.le_trans (Nat.le_of_eq len.1.symm) len.2)
  have captured : v.bytes q.memory = (Dest.observe e.d e.layout q).value id.toNat := by
    simpa [Dest.observe,lt] using bytes
  rw [← captured, ← borrowLen_eq good] at len
  exact ⟨_,read,good,captured,len.1.symm,len.2⟩

theorem valid_span (q : Dest.State σ) (id : UInt16) (v : Operand.Borrow) (h : v.valid q.memory) :
    v.valid (CellRelease.call q id).memory := by cases v <;> exact h

theorem decCount (n : UInt16) (pos : 0 < n.toNat) : (n-1).toNat = n.toNat-1 :=
  UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.mpr pos)

end RegScript.CSource.PolicyStack
