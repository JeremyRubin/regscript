import RegScript.CSource.Workspace.Resident
import RegScript.CSource.Physical.Registers

namespace RegScript.CSource.Workspace
open VM CellWrite

/-- As in ResidentRegisters, block zero is relative to the start of
the payload. Its extent can include the arena after the registers. -/
def layout (w : DeclaredWorkspace.Workspace) (overflow : Nat → Pointer) : Layout :=
  ⟨⟨0,0⟩,w.cellWidth,w.residentSlots,overflow⟩

private theorem named {w : DeclaredWorkspace.Workspace} (width : w.cellWidth = 520)
    (overflow : Nat → Pointer) (r : Register) :
    (layout w overflow).ptr r.val = ResidentRegisters.layout.ptr r.val := by
  have live (l : Layout) : l.resident r.val := Layout.resident_iff.mpr (Or.inl r.isLt)
  rw [Layout.ptr, if_pos (live _), Layout.ptr, if_pos (live _)]
  simp only [Layout.inlinePtr, layout, width, ResidentRegisters.layout]

theorem register_bound {a : Allocator} (fits : a.fits) {s : Storage} (offset : s.offset ≤ a.header)
    {pre : UInt64} {bytes : Nat} {st : State} {w : DeclaredWorkspace.Workspace}
    (made : create a pre = some (.returned (.base bytes) st))
    (view : resident s st.fields = some w) (overflow : Nat → Pointer) (r : Register) :
    let p := (layout w overflow).ptr r.val
    p = ⟨0,520*r.val⟩ ∧ p.offset + 520 ≤ 7800 ∧ s.offset + 7800 ≤ bytes := by
  obtain ⟨width,lo,_,_,bound,_⟩ := payload_bound fits offset made view
  rw [width] at bound
  have i := r.isLt
  dsimp only
  rw [named width, ResidentRegisters.address]
  exact ⟨rfl,by dsimp only; omega,by omega⟩

theorem register_read {w : DeclaredWorkspace.Workspace} (width : w.cellWidth = 520)
    (overflow : Nat → Pointer) (fetch : Operand.Fetch Unit)
    (f : ResidentRegisters.File) (r : Register) :
    Operand.readCell fetch (layout w overflow) f.memory r.val =
      some (.cell ⟨some (ResidentRegisters.layout.ptr r.val),(f.memory.length r.val).toNat⟩) := by
  have short : (f.memory.length r.val).toNat ≤ (layout w overflow).width := by
    simpa only [layout,width] using f.sizes r
  simp only [Operand.readCell,cell_code,RestrictedC.externalCell,RestrictedC.CellLimit.eval,
    Nat.not_lt_of_ge short, ↓reduceIte,named width]

/-- Any providers produce the physical file's exact poststate. A
register write can borrow from the suffix but cannot modify it. -/
theorem register_write {w : DeclaredWorkspace.Workspace} (width : w.cellWidth = 520)
    (overflow : Nat → Pointer) (p : Providers Unit) (f : ResidentRegisters.File)
    (r : Register) (v : CellWrite.Span) (valid : v.valid f.memory) (short : v.len ≤ 520) :
    let next := (f.put r v short).memory
    CellWrite.call p (layout w overflow) f.memory r.val v = some (true,next) ∧
    ∀ i, 7800 ≤ i → next.byte ⟨0,i⟩ = f.memory.byte ⟨0,i⟩ := by
  have reg := r.isLt
  have live : (layout w overflow).resident r.val := Layout.resident_iff.mpr (Or.inl reg)
  have bounded : r.val < slotCount := by change r.val < 1015; omega
  have small : v.len ≤ (layout w overflow).width := by simpa only [layout,width] using short
  have room : ((layout w overflow).ptr r.val).offset + v.len ≤
      f.memory.capacity ((layout w overflow).ptr r.val).block := by
    rw [named width,ResidentRegisters.address]
    have := f.backed
    dsimp only
    omega
  have result := (resident_replaces p (fun _ _ _ => []) _ f.memory r.val v live bounded valid
    small (by omega) room).1
  rw [named width] at result
  refine ⟨result,?_⟩
  intro i outside
  have away : ¬i < 520*r.val + v.len := by omega
  cases h : v.data <;> simp [ResidentRegisters.File.put,inlineWrite,h,Memory.setLength,
    memmove,ResidentRegisters.address,away]

end RegScript.CSource.Workspace
