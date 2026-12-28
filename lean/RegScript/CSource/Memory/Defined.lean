import RegScript.CSource.Walk.ProgramReader
import RegScript.CSourcePolicyRead

namespace RegScript.CSource
namespace Reader

/-- The outer option records whether the imported byte load was defined.
EOF is a normal return and preserves the caller's byte. -/
theorem load_defined {r : Reader} {memory : Bytes} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (out : UInt8) :
    ∃ ok next value, load memory r out = some (ok,next,value) ∧ next.Live memory sizeMax ∧
      if ok then next = r.skip 1 ∧ r.unread memory = value :: next.unread memory
      else r.pos = r.len ∧ next = r ∧ value = out := by
  by_cases eof : r.pos = r.len
  · exact ⟨false,r,out,byte_eof memory r out eof,live,by simp [eof]⟩
  obtain ⟨b,read,_,_,valid,suffix⟩ :=
    Walk.ProgramReader.resident live (Nat.lt_of_le_of_ne live.cursor eof)
  have same : load memory r out = load memory r 0 := by
    simp [load_eq,RestrictedC.rsByte,RestrictedC.runByte,eof]
  exact ⟨true,r.skip 1,b,same.trans read,valid,by simp [suffix]⟩

/-- A successful borrow can itself be used as a live reader, even at
length zero. Ignoring the span still advances the cursor. Rejection
preserves both the reader and any prior output. -/
theorem take_defined {r : Reader} {memory : Bytes} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (n : Nat) (out : Option Span) :
    ∃ ok next result,
      (Clang.read importedTake).bind (CursorIR.span n r out) = some (ok,next,result) ∧
      next.Live memory sizeMax ∧
      if ok then next = r.skip n ∧ result.isSome = out.isSome ∧
        ∀ s, result = some s → s.len = n ∧ Live ⟨s,0⟩ memory sizeMax ∧
          unread ⟨s,0⟩ memory = (r.unread memory).take n
      else r.len - r.pos < n ∧ next = r ∧ result = out := by
  have exec : (Clang.read importedTake).bind (CursorIR.span n r out) =
      some (take n r out) := (Option.some_get _).symm
  rw [exec,take_eq]
  split
  · rename_i fits
    refine ⟨true,r.skip n,_,rfl,skip_live live fits,?_⟩
    simp only [if_true,Option.isSome_map,Option.map_eq_some_iff,true_and]
    rintro s ⟨_,_,rfl⟩
    refine ⟨rfl,⟨Nat.zero_le _,?_,?_,?_⟩,?_⟩
    · have := live.fits
      dsimp
      omega
    · have backing := live.backing
      have := live.cursor
      cases ptr : r.data <;> simp [ptr] at backing ⊢ <;> omega
    · simp only [Option.map_eq_none_iff]
      intro ptr
      have := live.nullEmpty ptr
      omega
    · simpa [unread] using borrowed_bytes live fits
  · rename_i short
    exact ⟨false,r,out,rfl,live,by simp [Nat.lt_of_not_ge short]⟩

end Reader

namespace PolicyRead

/-- Short and nonminimal encodings can consume different prefixes. In
both cases the imported CompactSize reader leaves a live cursor. -/
theorem compact_defined {r : Reader} {memory : Bytes} {sizeMax : Nat}
    (live : r.Live memory sizeMax) :
    ∃ reply, executeCompact memory r = some reply ∧ reply.reader.Live memory sizeMax := by
  refine ⟨_,compact_execute live,?_⟩
  rw [CompactIR.expected,byte_step live]
  cases xs : r.unread memory with
  | nil => exact live
  | cons b bs =>
    have len := Reader.unread_length live
    rw [xs,List.length_cons] at len
    have next := Reader.skip_live live (n := 1) (by omega)
    simp only [List.head?_cons,Option.map_some]
    split
    · exact next
    · dsimp only [CompactIR.expectedLong]
      rw [Reader.payload_step next,Reader.unread_length next]
      by_cases fits : RestrictedC.compactProgram.width b ≤ (r.skip 1).len - (r.skip 1).pos
      · rw [if_pos fits]
        exact Reader.skip_live next fits
      · rw [if_neg fits]
        exact next

end PolicyRead
end RegScript.CSource
