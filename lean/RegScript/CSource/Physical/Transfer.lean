import RegScript.CSource.Physical.Receive

namespace RegScript.CSource.ResidentRegisters
open CellWrite VM

/-- A staging copy can only affect block two during the call.
Compare every byte after giving that block back, including stale
bytes beyond the new length and any overlapping source. -/
theorem File.put_staged (f : File) (r : Register) (v : CellWrite.Span)
    (ok : v.valid f.memory) (short : v.len ≤ 520)
    (size : (v.bytes f.memory).length ≤ 520) :
    f.put r v short = (f.write r (v.bytes f.memory) size).releaseArgument f := by
  apply File.ext
  have length : (v.bytes f.memory).length = v.len := by
    cases p : v.data <;> simp [CellWrite.Span.valid,CellWrite.Span.bytes,readBytes,p] at ok ⊢
    omega
  cases p : v.data with
  | none =>
    have zero : v.len = 0 := by simpa [CellWrite.Span.valid,p] using ok
    simp only [File.put,File.releaseArgument,File.write,File.argument,argumentMemory,inlineWrite,
      temporary,Memory.setLength,p,length,zero,Memory.mk.injEq]
    simp [memmove]
    constructor <;> funext q <;> repeat' first | rfl | split | omega
  | some src =>
    simp only [File.put,File.releaseArgument,File.write,File.argument,argumentMemory,inlineWrite,
      temporary,Memory.setLength,address,p,length,Memory.mk.injEq]
    refine ⟨?_,?_,by trivial,by trivial⟩
    · funext b
      by_cases h : b = 2 <;> simp [h]
    · funext q
      simp only [memmove]
      by_cases dst : q.block = 0 ∧ 520*r.val ≤ q.offset ∧ q.offset < 520*r.val + v.len
      · have idx : q.offset - 520*r.val < v.len := by omega
        have lt : q.offset - 520*r.val < (v.bytes f.memory).length := by rwa [length]
        simp only [dst,if_true,Pointer.add,Nat.zero_add,
          List.getElem?_eq_getElem lt,Option.getD_some]
        simp [CellWrite.Span.bytes,p,readBytes,Pointer.add]
      · by_cases h : q.block = 2 <;> simp [dst,h]

variable {bankBytes : Nat} {a : BankStorage.Arena}

theorem File.receive_computed (f : File) (b : BatchCursor.Storage) (r : Register)
    (span : CellWrite.Span) (ok : span.valid (f.shared b bankBytes a))
    (short : span.len ≤ 520) (size : (span.bytes (f.shared b bankBytes a)).length ≤ 520) :
    (f.withBanks b bankBytes a).receive providers r span ok short =
      f.computed b bankBytes a r (span.bytes (f.shared b bankBytes a)) size := by
  let input := f.withBanks b bankBytes a
  refine (input.receive_eq providers r span ok short).trans ?_
  refine (input.put_staged r span ok short size).trans ?_
  rw [File.computed_eq]
  unfold input
  apply File.ext
  simp only [File.releaseArgument,File.withBanks,write_shared,Memory.mk.injEq]
  refine ⟨?_,?_,by trivial,by trivial⟩
  · funext i
    split
    · subst i
      rcases b.separated with h | h <;> simp [File.shared,h]
    · rfl
  · funext p
    split
    · rename_i tmp
      rcases b.separated with h | h <;> simp [File.shared,tmp,h]
    · rfl

/-- The cursor image travels beside the machine between arguments.
Reattaching either image replaces only bytes from that reservation. -/
theorem File.computed_rebase (f : File) (b : BatchCursor.Storage) (mem : BankMemmove.Memory)
    (r : Register) (v : Bytes) (size : v.length ≤ 520) :
    (f.computed b bankBytes a r v size).withBanks {b with mem} bankBytes a =
      f.computed {b with mem} bankBytes a r v size := by
  rw [File.computed_eq,File.computed_eq]
  apply File.ext
  simp only [File.withBanks,File.releaseArgument,File.shared,Memory.mk.injEq]
  refine ⟨?_,?_,by trivial,by trivial⟩
  · funext i
    rcases b.separated with h | h <;> simp only [h] <;> repeat' first | rfl | split | omega
  · funext p
    rcases b.separated with h | h <;> simp only [h] <;> repeat' first | rfl | split | omega

end RegScript.CSource.ResidentRegisters
