import RegScript.CRead

namespace RegScript.VM

@[export regscript_read_stack_fits]
def readStackFits (work : UInt32) (available : UInt64) (count : UInt8) (depth : UInt32) : Bool :=
  readFits work available count && depth < 1000

/-- Destination 15 pushes onto the main stack, after paying the dispatch
unit. Both stacks share the 1,000-cell limit. -/
theorem readStack_correct (ctx : Context) (frame : ExecFrame) (offset : Nat)
    (st : Machine) (count : UInt8) (work depth : UInt32) (available : UInt64)
    (balance : st.work = work.toNat) (length : st.stream.length = available.toNat)
    (cells : st.stack.length + st.alt.length = depth.toNat) :
    execInstr ctx frame (.op offset 15 [count]) st =
      if readStackFits work available count depth then
        some {st with
          work := st.work - 1
          stream := st.stream.drop count.toNat
          stack := st.stream.take count.toNat :: st.stack}
      else none := by
  rw [execRead_eq_write ctx frame offset st 15 count work available (by decide) balance length]
  have room : (depth < 1000) ↔ st.stack.length + st.alt.length < 1000 := by
    rw [cells, UInt32.lt_iff_toNat_lt]
    rfl
  have width : min count.toNat st.stream.length ≤ 520 := by
    have := count.toNat_lt
    omega
  cases h : readFits work available count <;>
    by_cases hd : st.stack.length + st.alt.length < 1000 <;>
    simp [Machine.write, readStackFits, guard, width, h, room, hd]

/-- C appends a cell ID to the main stack's bottom-first order. Reading it
newest-first gives precisely the Lean push when that ID was free. -/
theorem decodeStack_push (order : List UInt16) (id : UInt16) (value : Bytes)
    (before after : UInt16 → Bytes) (free : id ∉ order) (written : after id = value)
    (preserved : ∀ other, other ≠ id → after other = before other) :
    (order ++ [id]).reverse.map after = value :: order.reverse.map before := by
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, written, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro other live
  apply preserved
  intro eq
  exact free (eq ▸ List.mem_reverse.mp live)

end RegScript.VM
