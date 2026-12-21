import RegScript.RV.Load.Existing
import RegScript.RV.Load.Pages
import RegScript.RV.Emit.PagedWire

namespace RegScript.RVReadLiterals
open RV64 RVSlot Zstd Zstd.LiteralSource RVEmitLiterals
open RVCopyLiterals (Host TableMemory PlainAt)
open RVPagedMatch (pageData reported)

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

/-- Two linked helper calls for a full raw, repeated or reused section. The caller sets
the emitter's frame, output and literal pointers. The length comes from
the returned literal record and the emitter runs on that same RAM. -/
theorem drive_existing_pages {r q : Registers} {m initial : RAM} {host : Host} {visit : Visitor}
    {f src sp out base start work visitor ctx last : Nat} {body physical h}
    (input old : ByteArray) (tree : Option Huffman)
    (ok : admit body physical = some h) (valid : Valid host visit (q 1) visitor)
    (layout : Layout r f src input.size) (room : StreamRoom r f src input.size)
    (stable : StableSpan sp out src input.size)
    (buffer : src+input.size ≤ base ∨ base+min h.size 131072 ≤ src)
    (present : ∀ prev, tree = some prev →
      ReuseArea r f src input.size sp out base (min h.size 131072) work ∧
      TableMemory m prev (r 10) work)
    (absent : byteAt input 0 % 4 = 3 → tree = none → FrameLog r m f 0)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (mode : byteAt input 0 % 4 ≠ 2)
    (paging : Paging h sp out (r 13) base start)
    (prior : PriorOutput r f h out base start visitor ctx last initial old m)
    (budget : old.size+r 12 ≤ h.size)
    (stack : Stack q sp) (frame : q 10 = r 10) (output : q 11 = out) (lit : q 12 = r 13) :
    let run := (linked readLiteralsBytes 285 r).drive m
    let wire := wireReadLiterals bitRead input (r 12) tree
    match LiteralSource.load input (r 12) tree with
    | none => Returned r 0 run.1 ∧ wire = none
    | some (ss, next, tail) =>
      let n := readLE run.2 4 (r 13+12)
      let args := put q 13 n
      let fuel := 20+243*n
      Returned r 1 run.1 ∧ next = tree ∧ n = remaining ss ∧
      readLE run.2 8 (r 11+8) = tail.size ∧
      PlainAt run.2 (readLE run.2 8 (r 11)) tail 0 tail.size ∧
      ∃ regs after, ∃ emitted : ByteArray,
        service host visit (q 1) visitor fuel (2*n+1)
          ((linked emitLiteralsBytes (fuel+30) args).drive run.2) = some (regs, after,
            (reported visitor h.size old.size emitted.size).map (pageData ctx h.size (memory emitted.data))) ∧
        Preserved args regs ∧ (∀ prev, tree = some prev → TableMemory after prev (r 10) work) ∧
        Unchanged out (r 13) base (min h.size 131072) (savedRam args sp run.2) after ∧
        readLE after 4 (out+8) = emitted.size ∧
        match wire with
        | none => regs 10 = 0 ∧ Stopped old n ss emitted
        | some (bytes, final, rest) =>
          regs 10 = 1 ∧ emitted = old ++ bytes ∧ bytes.size = n ∧ final = tree ∧ rest = tail ∧
          readLE after 4 (r 13+12) = 0 ∧
          PageState h sp out (r 13) base start (r 10) visitor ctx last 0 initial (old ++ bytes) [] after := by
  intro run wire
  have loaded := drive_existing_load input tree layout room stable buffer present absent
    length pointer data mode
  unfold run wire
  dsimp only at loaded
  generalize (linked readLiteralsBytes 285 r).drive m = result at loaded ⊢
  cases parsed : LiteralSource.load input (r 12) tree with
  | none =>
    rw [parsed] at loaded
    refine ⟨loaded, ?_⟩
    rw [← readLiterals_eq, ← wordRead_eq, ← eager_eq, eager, parsed]
    rfl
  | some triple =>
    obtain ⟨ss, next, tail⟩ := triple
    rw [parsed] at loaded
    obtain ⟨ret, sameTree, writes, left, unread, active, suffix, rfl, checked, streams, bound⟩ := loaded
    subst next
    have state := writes.pages paging prior streams
    have count := streams.count
    let args := put q 13 (remaining active)
    have prepared : Stack args sp := by
      refine ⟨stack.addr, stack.room, stack.sp, ?_⟩
      intro i
      have := layout.fits 12
      unfold args put
      split
      · omega
      · exact stack.fits i
    have same : args 10 = r 10 := frame
    rw [← same] at state
    obtain ⟨regs, after, emitted, serviceRun, keep, unchanged, pos, final⟩ :=
      drive_paged_wire (r := args) ok valid paging prepared state output lit rfl (by omega)
        checked parsed
    rw [same] at final
    dsimp only
    rw [count, checked.count]
    refine ⟨ret, rfl, rfl, left, unread, regs, after, emitted, serviceRun, keep,
      ?_, unchanged, pos, ?_⟩
    · intro prev eq
      obtain ⟨area, table⟩ := present prev eq
      exact area.after_emit (writes.table area table) unchanged
    cases read : wireReadLiterals bitRead input (r 12) tree with
    | none =>
      rw [read] at final
      exact ⟨final.1, final.2.append_end checked⟩
    | some triple =>
      rw [read] at final
      exact final

end RegScript.RVReadLiterals
