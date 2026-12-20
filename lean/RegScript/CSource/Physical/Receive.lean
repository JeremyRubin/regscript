import RegScript.CSource.Physical.Borrow
import RegScript.CSource.Physical.Read

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

/-- Run the imported cell writer on the saved pointer. The inline
case cannot invoke either provider and returns a backed file. -/
def File.receive (f : File) (p : Providers Unit) (r : Register) (span : CellWrite.Span)
    (valid : span.valid f.memory) (short : span.len ≤ 520) : File :=
  let result := call p layout f.memory r.val span
  have ok : result = some (true,(f.put r span short).memory) :=
    (f.put_source p r span valid short {registers := f.view} rfl).1
  let m := (result.get (by simp [ok])).2
  have same : m = (f.put r span short).memory := by simp [m,ok]
  ⟨m,by rw [same]; exact (f.put r span short).backed,
    by rw [same]; exact (f.put r span short).sizes⟩

theorem File.receive_eq (f : File) (p : Providers Unit) (r : Register) (span : CellWrite.Span)
    (valid : span.valid f.memory) (short : span.len ≤ 520) :
    f.receive p r span valid short = f.put r span short := by
  have ok := (f.put_source p r span valid short {registers := f.view} rfl).1
  simp only [File.receive,ok,Option.get_some]

theorem File.peekSpan_valid (f : File) (b : BatchCursor.Storage) {t : Table} {bankBytes : Nat}
    (valid : t.valid) (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {id age : Nat} {span : CellWrite.Span} (hit : f.peekSpan b bankBytes t id age = some span) :
    span.len ≤ 520 ∧ span.valid (f.shared b bankBytes t.arena) := by
  have read := f.peek_eq b valid fits bound id age
  rw [File.peek,hit,Option.map_some] at read
  cases selected : t.banks[id]? with
  | none => simp [File.peekSpan,selected] at hit
  | some d =>
    obtain ⟨live,short,ok,_⟩ := peek_span f b bound valid fits selected read.symm
    simp only [File.peekSpan,selected,guard,live,if_true,bind,pure,Option.bind_some] at hit
    cases hit
    exact ⟨short,ok⟩

/-- A materialized argument only lives for the duration of the
call. Restore block two without changing any payload or length
in the verifier's own allocations. -/
def File.releaseArgument (out original : File) : File where
  memory := {out.memory with
    capacity := fun b => if b = 2 then original.memory.capacity b else out.memory.capacity b
    byte := fun p => if p.block = 2 then original.memory.byte p else out.memory.byte p}
  backed := out.backed
  sizes := out.sizes

theorem File.releaseArgument_view (out original : File) :
    (out.releaseArgument original).view = out.view := by
  funext r
  simp [File.view,MemoryServices.registers,slotValue,File.releaseArgument,
    (show layout.width = 520 from rfl),out.sizes r,address,readBytes,Pointer.add]

theorem File.ext (x y : File) (same : x.memory = y.memory) : x = y := by
  cases x; cases y; cases same; rfl

/-- Computed operands use a temporary in block two. Execute
write_cell with both resident and separately allocated banks present. -/
def File.computed (f : File) (b : BatchCursor.Storage) (bankBytes : Nat)
    (a : BankStorage.Arena) (r : Register) (v : Bytes) (short : v.length ≤ 520) : File :=
  let input := (f.withBanks b bankBytes a).argument v
  let written := input.receive providers r (temporary v)
    (by simp [input,temporary,File.argument,argumentMemory,CellWrite.Span.valid]) short
  written.releaseArgument f

theorem File.computed_eq (f : File) (b : BatchCursor.Storage) (bankBytes : Nat)
    (a : BankStorage.Arena) (r : Register) (v : Bytes) (short : v.length ≤ 520) :
    f.computed b bankBytes a r v short =
      ((f.write r v short).withBanks b bankBytes a).releaseArgument f := by
  let input := (f.withBanks b bankBytes a).argument v
  have ok : (temporary v).valid input.memory := by
    simp [input,temporary,File.argument,argumentMemory,CellWrite.Span.valid]
  apply congrArg (fun out : File => out.releaseArgument f)
  refine (input.receive_eq providers r (temporary v) ok short).trans ?_
  exact File.ext _ _ (write_shared (bankBytes := bankBytes) f b a r v short).symm

theorem File.computed_view (f : File) (b : BatchCursor.Storage) (bankBytes : Nat)
    (a : BankStorage.Arena) (r : Register) (v : Bytes) (short : v.length ≤ 520)
    (s : ReleaseMachine.State) (regs : s.registers = f.view) :
    ReleaseMachine.write r.val v s =
      some ((),{s with registers := (f.computed b bankBytes a r v short).view}) := by
  rw [File.computed_eq,File.releaseArgument_view,withBanks_view]
  exact f.write_eq r v short s regs

end RegScript.CSource.ResidentRegisters
