import RegScript.CSource.Physical.Peek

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

end RegScript.CSource.ResidentRegisters
