import RegScript.RVSlotOptimized
import RegScript.RV64
import RegScript.RVImage
import RegScript.RVSlotMachine

namespace RegScript.RVSlot
open RV64 Zstd

variable (m : Alu)
private def result (amount word : Nat) : Trace :=
  .ret (m.plus (m.mask (m.shift word amount) 63) 0)

/-- Symbolic execution through both conditional jumps. The value
returned by the first load determines the next two addresses. -/
private def effects (out i : Nat) : Trace :=
  if i < m.plus 0 64 then .ret (m.plus i 0) else
  .read 8 (m.plus out 16) fun tape =>
    let scaled := m.subWord (m.left i 3) (m.left i 1)
    let p := m.plus tape (m.shift (m.plus scaled (2^64 - 384)) 3)
    .read 1 (m.plus p 0) fun lo =>
      let amount := m.mask scaled 6
      if amount < m.plus 0 3 then result m amount lo else
      .read 1 (m.plus p 1) fun hi => result m amount (m.join (m.left hi 8) lo)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem execute (regs : Registers) :
    run m (load slotBytes 0) 20 0 regs = effects m (regs 10) (regs 11) := by rfl

/-- Derive all memory requests from the generated reader. A direct slot
does not even fetch the tape pointer. All addresses are natural sums. -/
def events (tape : ByteArray) (out base i : Nat) : List Event :=
  match RestrictedC.pageSlot.access Native.slots i with
  | .done _ => []
  | .read _ start size =>
    .read 8 (out + 16) base :: .read 1 (base + start) (byteAt tape start) ::
      match size with
      | .byte => []
      | .le16 => [.read 1 (base + start + 1) (byteAt tape (start + 1))]

private theorem add_fits {a b : Nat} (h : a + b < 2^64) : add a b = a + b :=
  Nat.mod_eq_of_lt h

/-- Given the requested loads, the linked code returns the optimized
slot within 20 instructions. The output record contains an eight-byte
tape pointer at offset 16. The caller supplies readable, aligned storage. -/
theorem call_optimized (tape : ByteArray) (regs : Registers) {out base i : Nat}
    (record : out + 24 ≤ 2^64) (backing : base + tape.size ≤ 2^64)
    (small : i * 2048 < 4000000) (room : offset i + width i ≤ tape.size) :
    (call slotBytes 20 out i regs).matches (events tape out base i) (optimized tape i) := by
  rw [call, execute]
  change (effects rv out i).matches _ _
  simp only [effects, result, rv, show add 0 64 = 64 by decide, show add 0 3 = 3 by decide,
    events, access_eq, optimized]
  by_cases direct : i < 64
  · simp only [direct, if_true, Trace.matches, Trace.reaches]
    exact Nat.mod_eq_of_lt (by omega)
  unfold width at room
  rw [if_neg direct] at room
  have fits : base + offset i < 2^64 := by split at room <;> omega
  have lo : byteAt tape (offset i) < 256 := UInt8.toNat_lt _
  simp only [direct, if_false, Trace.matches, Trace.reaches, true_and,
    show subw (slli i 3) (slli i 1) = x i from rfl, machine_offset direct small,
    machine_shift small, add_fits (by omega : out + 16 < 2^64), add_fits fits,
    add_fits (by omega : base + offset i + 0 < 2^64), Nat.add_zero]
  refine ⟨by omega, lo, ?_⟩
  by_cases one : shift i < 3
  · simp only [one, if_true, Trace.reaches]
    exact machine_result (by omega)
  · rw [if_neg one] at room
    have hi : byteAt tape (offset i + 1) < 256 := UInt8.toNat_lt _
    obtain ⟨join, bound⟩ := pair lo hi
    simp only [one, if_false, Trace.reaches, join, machine_result bound, true_and, and_true]
    exact ⟨add_fits (by omega), hi⟩

def schedule (h : Prefix) : ByteArray := ⟨(h.tape.map UInt8.ofBitVec).toArray⟩

/-- Admission supplies both the page arithmetic bound and the exact
number of tape bytes for the chosen page, including a short final page. -/
theorem call_admitted (regs : Registers) {body physical h out base i}
    (ok : admit body physical = some h) (present : i * Native.page < h.size)
    (record : out + 24 ≤ 2^64) (backing : base + h.tape.length ≤ 2^64) :
    offset i + width i ≤ h.tape.length ∧
    (call slotBytes 20 out i regs).matches (events (schedule h) out base i)
      (pageSlot wordRead (schedule h) i) := by
  have room := read_bounds ok present
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  refine ⟨room, ?_⟩
  rw [← wire_eq]
  exact call_optimized _ regs record (by rwa [size])
    (Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1) (by rwa [size])

end RegScript.RVSlot
