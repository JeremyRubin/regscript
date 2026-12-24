import RegScript.CSource.Memory.Registers

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite

/-- The standard memory workspace stores the fifteen named cells in the
first 7800 payload bytes. Block zero names this workspace allocation. -/
def layout : Layout := ⟨⟨0,0⟩,520,15,fun i => ⟨i+2,0⟩⟩

def providers : Providers Unit := ⟨fun m _ => (none,m),fun m _ _ => (false,m)⟩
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

def argumentMemory (m : Memory Unit) (block : Nat) (v : Bytes) : Memory Unit :=
  {m with
    capacity := fun b => if b = block then v.length else m.capacity b
    byte := fun p => if p.block = block then v[p.offset]?.getD 0 else m.byte p}

theorem argument_bytes (m : Memory Unit) (block : Nat) (v : Bytes) :
    readBytes (argumentMemory m block v).byte ⟨block,0⟩ v.length = v := by
  apply List.ext_getElem
  · simp [readBytes]
  · intro i _ j
    simp [readBytes,argumentMemory,Pointer.add,List.getElem?_eq_getElem j]

/-- Blocks zero and one name the workspace and optional bank allocation.
A materialized register input must leave both of them intact. -/
def File.argument (f : File) (v : Bytes) : File where
  memory := argumentMemory f.memory 2 v
  backed := f.backed
  sizes := f.sizes

def temporary (v : Bytes) : CellWrite.Span := ⟨some ⟨2,0⟩,v.length⟩

private theorem argument_view (f : File) (v : Bytes) : (f.argument v).view = f.view := by
  funext r
  have size := f.sizes r
  simp [File.view,MemoryServices.registers,slotValue,File.argument,argumentMemory,(show layout.width = 520 from rfl),size,
    address,readBytes,Pointer.add]

def File.write (f : File) (r : Register) (v : Bytes) (short : v.length ≤ 520) : File :=
  (f.argument v).put r (temporary v) short

theorem File.write_eq (f : File) (r : Register) (v : Bytes) (short : v.length ≤ 520)
    (s : ReleaseMachine.State) (regs : s.registers = f.view) :
    ReleaseMachine.write r.val v s = some ((),{s with registers := (f.write r v short).view}) := by
  have valid : (temporary v).valid (f.argument v).memory := by simp [temporary,File.argument,argumentMemory,CellWrite.Span.valid]
  have result := ((f.argument v).put_source providers r (temporary v) valid short s (by rw [argument_view]; exact regs)).2
  have bytes : (temporary v).bytes (f.argument v).memory = v := argument_bytes f.memory 2 v
  rwa [MemoryServices.write_eq,bytes] at result

/-- RESTORE selects entire register cells, lengths and bytes together.
Every byte outside the named cells remains in the callee's state. -/
def File.restore (mask : Nat) (saved result : File) : File where
  memory := {result.memory with
    length := fun i => if i < 15 ∧ ¬ mask.testBit i then saved.memory.length i
      else result.memory.length i
    byte := fun p => if p.block = 0 ∧ p.offset < 7800 ∧ ¬ mask.testBit (p.offset/520)
      then saved.memory.byte p else result.memory.byte p}
  backed := result.backed
  sizes r := by
    dsimp only
    split
    · exact saved.sizes r
    · exact result.sizes r

theorem File.restore_view (mask : Nat) (saved result : File) :
    (File.restore mask saved result).view =
      fun r => if mask.testBit r.val then result.view r else saved.view r := by
  funext r
  have live := r.isLt
  have width : layout.width = 520 := rfl
  have bound (i : Nat) (lt : i < 520) : 520*r.val + i < 7800 ∧ (520*r.val + i)/520 = r.val :=
    by omega
  cases bit : mask.testBit r.val <;>
    simp [File.view,MemoryServices.registers,slotValue,File.restore,bit,live,width,
      saved.sizes r,result.sizes r,address,readBytes,Pointer.add] <;>
    intro i hi
  · have here := bound i (Nat.lt_of_lt_of_le hi (saved.sizes r))
    simp [here,bit]
  · have here := bound i (Nat.lt_of_lt_of_le hi (result.sizes r))
    simp [here,bit]

end RegScript.CSource.ResidentRegisters
