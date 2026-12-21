import RegScript.RV.Emit.Paged
import RegScript.RV.Emit.Parsed
import RegScript.RV.Emit.Extract

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Host)
open RVPagedMatch (pageData reported)

set_option maxRecDepth 16384

/-- Append a parsed section to an arbitrary prior output prefix. The wire
reader fixes the result bytes, next tree and tail. On rejection the
observer sees only pages completed before the first failing fragment. -/
theorem drive_paged_wire {r : Registers} {m initial : RAM} {host : Host} {visit : Visitor}
    {visitor ctx last sp out lit base start n limit : Nat} {body physical h}
    {ss suffix : List LiteralSource.Segment} {old payload tail : ByteArray} {prior next : Option Huffman}
    (ok : admit body physical = some h) (valid : Valid host visit (r 1) visitor)
    (layout : Paging h sp out lit base start) (stack : Stack r sp)
    (state : PageState h sp out lit base start (r 10) visitor ctx last n initial old ss m)
    (output : r 11 = out) (literals : r 12 = lit) (length : r 13 = n) (fits : old.size+n ≤ h.size)
    (extra : EndStream next suffix)
    (parsed : LiteralSource.load payload limit prior = some (ss ++ suffix, next, tail)) :
    let fuel := 20+243*n
    ∃ regs after, ∃ emitted : ByteArray,
      service host visit (r 1) visitor fuel (2*n+1)
          ((linked emitLiteralsBytes (fuel+30) r).drive m) = some (regs, after,
            (reported visitor h.size old.size emitted.size).map (pageData ctx h.size (memory emitted.data))) ∧
      Preserved r regs ∧ Unchanged out lit base (min h.size 131072) (savedRam r sp m) after ∧
      readLE after 4 (out+8) = emitted.size ∧
      match wireReadLiterals bitRead payload limit prior with
      | none => regs 10 = 0 ∧ Stopped old n ss emitted
      | some (bytes, tree, rest) =>
        regs 10 = 1 ∧ emitted = old ++ bytes ∧ bytes.size = n ∧ tree = next ∧ rest = tail ∧
        readLE after 4 (lit+12) = 0 ∧
        PageState h sp out lit base start (r 10) visitor ctx last 0 initial (old ++ bytes) [] after := by
  have := (prefix_bounds ok).2.1
  obtain ⟨regs, after, emitted, run, keep, same, pos, _, _, _, result⟩ :=
    drive_paged ok valid layout stack state output literals length (Nat.le_refl _)
      (by omega) fits
  refine ⟨regs, after, emitted, run, keep, same, pos, ?_⟩
  rw [state.input.wire extra parsed]
  have full (before : ByteArray) := copy_full before ss
  simp only [state.input.remaining] at full
  rw [full old, drain_from_empty] at result
  rw [full .empty]
  cases result' : LiteralSource.drain .empty ss with
  | none =>
    rw [result'] at result
    exact result
  | some bytes =>
    rw [result', Nat.sub_self] at result
    obtain ⟨status, output', size, final⟩ := result
    change (old ++ bytes).size = old.size+n at size
    rw [ByteArray.size_append] at size
    exact ⟨status, output', Nat.add_left_cancel size, rfl, rfl, final.input.count, final⟩

end RegScript.RVEmitLiterals
