import RegScript.CSource.Workspace.Resident
import RegScript.CSource.Physical.Registers

namespace RegScript.CSource.Workspace
open VM CellWrite

/-- As in ResidentRegisters, block zero is relative to the start of
the payload. Its extent can include the arena after the registers. -/
def layout (w : DeclaredWorkspace.Workspace) : Layout :=
  ⟨⟨0,0⟩,w.cellWidth⟩

private theorem named (w : DeclaredWorkspace.Workspace)
    (r : Register) :
    (layout w).ptr r.val = ResidentRegisters.layout.ptr r.val := by
  simp only [layout, w.width, ResidentRegisters.layout]

theorem register_bound {a : Allocator} (fits : a.fits) {s : Storage} (offset : s.offset ≤ a.header)
    {pre : UInt64} {bytes : Nat} {st : State} {w : DeclaredWorkspace.Workspace}
    (made : create a pre = some (.returned (.base bytes) st))
    (view : resident s st.fields = some w) (r : Register) :
    let p := (layout w).ptr r.val
    p = ⟨0,520*r.val⟩ ∧ p.offset + 520 ≤ 7800 ∧ s.offset + 7800 ≤ bytes := by
  obtain ⟨lo,_,_,bound,_⟩ := payload_bound fits offset made view
  rw [w.width] at bound
  have i := r.isLt
  dsimp only
  rw [named w, ResidentRegisters.address]
  exact ⟨rfl,by dsimp only; omega,by omega⟩

theorem register_read (w : DeclaredWorkspace.Workspace)
    (fetch : Operand.Fetch Unit)
    (f : ResidentRegisters.File) (r : Register) :
    Operand.readCell fetch (layout w) f.memory r.val =
      some (.cell ⟨some (ResidentRegisters.layout.ptr r.val),(f.memory.length r.val).toNat⟩) := by
  have short : (f.memory.length r.val).toNat ≤ (layout w).width := by
    simpa only [layout,w.width] using f.sizes r
  simp only [Operand.readCell,cell_code,RestrictedC.externalCell,RestrictedC.CellLimit.eval,
    Nat.not_lt_of_ge short, ↓reduceIte,named w]

/-- Any store callback produces the physical file's exact poststate. A
register write can borrow from the suffix but cannot modify it. -/
theorem register_write (w : DeclaredWorkspace.Workspace)
    (p : Providers Unit) (f : ResidentRegisters.File)
    (r : Register) (v : CellWrite.Span) (valid : v.valid f.memory) (short : v.len ≤ 520) :
    let next := (f.put r v short).memory
    CellWrite.call p (layout w) f.memory r.val v = some (true,next) ∧
    ∀ i, 7800 ≤ i → next.byte ⟨0,i⟩ = f.memory.byte ⟨0,i⟩ := by
  have reg := r.isLt
  have small : v.len ≤ (layout w).width := by simpa only [layout,w.width] using short
  have room : ((layout w).ptr r.val).offset + v.len ≤
      f.memory.capacity ((layout w).ptr r.val).block := by
    rw [named w,ResidentRegisters.address]
    have := f.backed
    dsimp only
    omega
  have result := (resident_replaces p (fun _ _ _ => []) _ f.memory r.val v reg valid
    small (by omega) room).1
  rw [named w] at result
  refine ⟨result,?_⟩
  intro i outside
  have away : ¬i < 520*r.val + v.len := by omega
  cases h : v.data <;> simp [ResidentRegisters.File.put,inlineWrite,h,Memory.setLength,
    memmove,ResidentRegisters.address,away]

end RegScript.CSource.Workspace
