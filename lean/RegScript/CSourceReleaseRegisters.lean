import RegScript.CSourceRegisterRead
import RegScript.CSourceMemoryServices

namespace RegScript.CSource.Operand
open CellWrite VM

/-- For an inline value the returned pointer refers to precisely the named
payload and length. Even a zero-length named value requires no callback. -/
theorem inline_read (f : Fetch σ) (d : Decoder σ) (l : Layout) (m : Memory σ) (slot : Nat)
    (short : (m.length slot).toNat ≤ l.width) :
    (readCell f l m slot).map (fun v => v.bytes m) = some (slotValue d l m slot) := by
  simp [readCell, cell_code, RestrictedC.externalCell, RestrictedC.CellLimit.eval, Nat.not_lt_of_ge short,
    Borrow.bytes, CellWrite.Span.bytes, slotValue, short]

end RegScript.CSource.Operand

namespace RegScript.CSource.MemoryServices
open VM ReleaseMachine CellWrite

/-- Named cells and bank slots occupy distinct allocations in the declared
machine. This projection covers a named cell before or after an in-place
write, including when the input overlaps the destination. -/
def registers (d : Decoder σ) (l : Layout) (m : Memory σ) : Register → Bytes :=
  fun r => slotValue d l m r.val

theorem register_source (f : Operand.Fetch σ) (d : Decoder σ) (l : Layout)
    (m : Memory σ) (s : State) (ord : Option Nat) (r : Register)
    (short : (m.length r.val).toNat ≤ l.width)
    (view : s.registers = registers d l m) :
    (Operand.readCell f l m r.val).map (fun span => (span.bytes m,s)) =
      source ord r.val.toUInt8 s := by
  have fits : r.val < 256 := by have := r.isLt; omega
  have num : r.val.toUInt8.toNat = r.val := UInt8.toNat_ofNat_of_lt' fits
  have read := Operand.inline_read f d l m r.val short
  have pair := congrArg (Option.map (fun x => (x,s))) read
  rw [Option.map_map] at pair
  rw [source_eq]
  simp [ReleaseMachine.source, num, r.isLt]
  change _ = some (s.registers r,s)
  rw [view]
  exact pair


theorem register_write (p : Providers σ) (d : Decoder σ) (l : Layout)
    (m : Memory σ) (s : State) (r : Register) (v : CellWrite.Span)
    (view : s.registers = registers d l m) (valid : v.valid m)
    (width : l.width ≤ 520) (short : v.len ≤ l.width)
    (backing : (l.ptr r.val).offset + v.len ≤ m.capacity (l.ptr r.val).block) :
    let next := inlineWrite m (l.ptr r.val) r.val v
    call p l m r.val v = some (true,next) ∧
    write r.val (v.bytes m) s = some ((),{s with registers := registers d l next}) := by
  have reg := r.isLt
  have ne : r.val ≠ 15 := by omega
  have res : l.resident r.val := Layout.resident_iff.mpr (Or.inl reg)
  have slots : r.val < slotCount := by change r.val < 1015; omega
  have size := Nat.le_trans short width
  obtain ⟨callEq,obs⟩ := resident_replaces p d l m r.val v res slots valid short (by omega) backing
  have byteCount : (v.bytes m).length = v.len := by
    cases pv : v.data with
    | none => simpa [CellWrite.Span.bytes, CellWrite.Span.valid, pv] using (show v.len = 0 by simpa [CellWrite.Span.valid,pv] using valid).symm
    | some ptr => simp [CellWrite.Span.bytes, pv, readBytes]
  have fields : (fun j : Register => if j.val = r.val then v.bytes m else s.registers j) =
      registers d l (inlineWrite m (l.ptr r.val) r.val v) := by
    funext j
    have jbound : j.val < slotCount := by change j.val < 1015; have := j.isLt; omega
    rw [view]
    exact (obs j.val (fun away =>
      l.resident_apart res (Or.inl j.isLt) slots jbound width away.symm)).symm
  refine ⟨callEq,?_⟩
  rw [write_eq]
  simp [ReleaseMachine.write, ne, reg, byteCount, size, guard]
  exact congrArg (fun regs => some ((),{s with registers := regs})) fields

end RegScript.CSource.MemoryServices
