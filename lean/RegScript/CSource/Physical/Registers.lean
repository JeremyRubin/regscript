import RegScript.CSource.Memory.Registers

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite

/-- The standard memory workspace stores the fifteen named cells in the
first 7800 payload bytes. Block zero names this workspace allocation. -/
def layout : Layout := ⟨⟨0,0⟩,520,15,fun i => ⟨i+2,0⟩⟩

private def providers : Providers Unit := ⟨fun m _ => (none,m),fun m _ _ => (false,m)⟩
private def decoder : Decoder Unit := fun _ _ _ => []
private def fetch : Operand.Fetch Unit := fun _ _ _ => none

theorem address (r : Register) : layout.ptr r.val = ⟨0,520*r.val⟩ := by
  have live : layout.resident r.val := Layout.resident_iff.mpr (Or.inl r.isLt)
  have bound := r.isLt
  rw [Layout.ptr,if_pos live]
  change (⟨0,0+(r.val*520)%2^32⟩ : Pointer) = ⟨0,520*r.val⟩
  rw [Nat.mod_eq_of_lt (by omega),Nat.zero_add,Nat.mul_comm]

structure File where
  memory : Memory Unit
  backed : 7800 ≤ memory.capacity 0
  sizes : ∀ r : Register,(memory.length r.val).toNat ≤ 520

def File.view (f : File) := MemoryServices.registers decoder layout f.memory

def empty (payload : Nat → UInt8) : File where
  memory := ⟨fun b => if b = 0 then 7800 else 0,fun p => payload p.offset,fun _ => 0,()⟩
  backed := by exact Nat.le_refl 7800
  sizes := fun _ => by exact Nat.zero_le 520

theorem empty_view (payload : Nat → UInt8) : (empty payload).view = fun _ => [] := by
  funext r; rfl

def File.read (f : File) (r : Register) :=
  (Operand.readCell fetch layout f.memory r.val).map (fun span => span.bytes f.memory)

theorem File.read_eq (f : File) (r : Register) : f.read r = some (f.view r) :=
  Operand.inline_read fetch decoder layout f.memory r.val (f.sizes r)

private theorem backing (f : File) (r : Register) (n : Nat) (bound : n ≤ 520) :
    (layout.ptr r.val).offset + n ≤ f.memory.capacity (layout.ptr r.val).block := by
  rw [address]
  have i := r.isLt
  have b := f.backed
  dsimp only; omega

/-- A write takes the borrowed pointer and length before committing its
destination. The pointer may name that very register or any other cell. -/
def File.put (f : File) (r : Register) (v : CellWrite.Span) (short : v.len ≤ 520) : File where
  memory := inlineWrite f.memory (layout.ptr r.val) r.val v
  backed := by cases p : v.data <;> simpa [inlineWrite,p,Memory.setLength] using f.backed
  sizes j := by
    have word : v.len.toUInt16.toNat = v.len := Nat.mod_eq_of_lt (by omega)
    have old := f.sizes j
    by_cases eq : j.val = r.val <;> cases p : v.data <;> simp only [inlineWrite,p,Memory.setLength,eq,↓reduceIte,word] <;> assumption

theorem File.put_source (f : File) (p : Providers Unit) (r : Register) (v : CellWrite.Span)
    (valid : v.valid f.memory) (short : v.len ≤ 520) (s : ReleaseMachine.State) (regs : s.registers = f.view) :
    call p layout f.memory r.val v = some (true,(f.put r v short).memory) ∧
    MemoryServices.write r.val (v.bytes f.memory) s =
      some ((),{s with registers := (f.put r v short).view}) :=
  MemoryServices.register_write p decoder layout f.memory s r v regs valid (by decide) short (backing f r _ short)

/-- Materialize an instruction's value operand as a readable span. All
named slots keep their original addresses and lengths. -/
private def File.argument (f : File) (v : Bytes) : File where
  memory := {f.memory with
    capacity := fun b => if b = 1 then v.length else f.memory.capacity b
    byte := fun p => if p.block = 1 then v[p.offset]?.getD 0 else f.memory.byte p}
  backed := f.backed
  sizes := f.sizes

private def temporary (v : Bytes) : CellWrite.Span := ⟨some ⟨1,0⟩,v.length⟩

private theorem argument_view (f : File) (v : Bytes) : (f.argument v).view = f.view := by
  funext r
  have size := f.sizes r
  simp [File.view,MemoryServices.registers,slotValue,File.argument,(show layout.width = 520 from rfl),size,
    address,readBytes,Pointer.add]

private theorem argument_bytes (f : File) (v : Bytes) : (temporary v).bytes (f.argument v).memory = v := by
  apply List.ext_getElem
  · simp [temporary,CellWrite.Span.bytes,readBytes]
  · intro i h j
    simp [temporary,CellWrite.Span.bytes,readBytes,File.argument,Pointer.add,List.getElem?_eq_getElem j]

def File.write (f : File) (r : Register) (v : Bytes) (short : v.length ≤ 520) : File :=
  (f.argument v).put r (temporary v) short

theorem File.write_eq (f : File) (r : Register) (v : Bytes) (short : v.length ≤ 520)
    (s : ReleaseMachine.State) (regs : s.registers = f.view) :
    ReleaseMachine.write r.val v s = some ((),{s with registers := (f.write r v short).view}) := by
  have valid : (temporary v).valid (f.argument v).memory := by simp [temporary,File.argument,CellWrite.Span.valid]
  have result := ((f.argument v).put_source providers r (temporary v) valid short s (by rw [argument_view]; exact regs)).2
  rwa [MemoryServices.write_eq,argument_bytes] at result

end RegScript.CSource.ResidentRegisters
