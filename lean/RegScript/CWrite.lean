import RegScript.CReadStack

namespace RegScript.VM

@[export regscript_write_fits]
def writeFits (dst : UInt8) (depth size : UInt16) : Bool :=
  size ≤ 520 && (dst < 15 || (dst == 15 && depth < 1000))

theorem write_correct (st : Machine) (dst : UInt8) (depth size : UInt16) (v : Bytes)
    (cells : depth.toNat = st.stack.length + st.alt.length) (width : size.toNat = v.length) :
    st.write dst.toNat v =
      if writeFits dst depth size then
        some (if dst < 15 then
          {st with registers := fun r => if r.val = dst.toNat then v else st.registers r}
        else {st with stack := v :: st.stack})
      else none := by
  have sizeOk : size ≤ 520 ↔ v.length ≤ 520 := by rw [UInt16.le_iff_toNat_le, width]; rfl
  have reg : dst < 15 ↔ dst.toNat < 15 := Iff.rfl
  have stack : (dst == 15) = true ↔ dst.toNat = 15 := by rw [beq_iff_eq]; exact UInt8.toNat_inj.symm
  have room : depth < 1000 ↔ st.stack.length + st.alt.length < 1000 := by
    rw [UInt16.lt_iff_toNat_lt, cells]; rfl
  simp only [Machine.write, writeFits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    sizeOk, reg, room, stack, guard, failure, Alternative.failure]
  by_cases h : v.length ≤ 520 <;> by_cases n : dst.toNat < 15 <;>
    by_cases s : dst.toNat = 15 <;> by_cases r : st.stack.length + st.alt.length < 1000 <;>
    simp [h, n, s, r]

end RegScript.VM
