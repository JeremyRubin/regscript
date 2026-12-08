import RegScript.Execute

namespace RegScript.VM

/-- A decoded READ must have work, a nonzero count and enough witness bytes. -/
@[export regscript_read_fits]
def readFits (work : UInt32) (available : UInt64) (count : UInt8) : Bool :=
  work != 0 && count != 0 && count.toUInt64 ≤ available

/-- All sixteen decoded READ headers pay and consume the same input before
applying the destination-specific write. -/
theorem execRead_eq_write (ctx : Context) (frame : ExecFrame) (offset : Nat)
    (st : Machine) (header count : UInt8) (work : UInt32) (available : UInt64)
    (opcode : header.toNat < 16) (balance : st.work = work.toNat)
    (length : st.stream.length = available.toNat) :
    execInstr ctx frame (.op offset header [count]) st =
      if readFits work available count then
        ({st with work := st.work - 1, stream := st.stream.drop count.toNat} : Machine).write
          header.toNat (st.stream.take count.toNat)
      else none := by
  have width : count.toNat ≤ 520 := by have := count.toNat_lt; omega
  have fits : (count.toUInt64 ≤ available) ↔ count.toNat ≤ st.stream.length := by
    rw [length, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
  have funded : (1 ≤ st.work) ↔ work ≠ 0 := by
    have zero : work.toNat = 0 ↔ work = 0 := UInt32.toNat_inj (a := work) (b := 0)
    rw [balance]
    exact (show 1 ≤ work.toNat ↔ work.toNat ≠ 0 by omega).trans (not_congr zero)
  by_cases hw : work = 0 <;> by_cases hn : count = 0 <;>
    by_cases hs : count.toNat ≤ st.stream.length <;>
    simp [execInstr, Machine.debit, base, Machine.read, readFits,
      Nat.div_eq_of_lt opcode, Nat.mod_eq_of_lt opcode, width, fits, funded, hw, hn, hs, guard]

/-- Reading `count` bytes into a named register consumes one dispatch unit.
The scalar test is exported to the C proof. -/
theorem readRegister_correct (ctx : Context) (frame : ExecFrame) (offset : Nat)
    (st : Machine) (dst : Register) (count : UInt8) (work : UInt32) (available : UInt64)
    (balance : st.work = work.toNat) (length : st.stream.length = available.toNat) :
    execInstr ctx frame (.op offset (UInt8.ofNat dst.val) [count]) st =
      if readFits work available count then
        some {st with
          work := st.work - 1
          stream := st.stream.drop count.toNat
          registers := fun r => if r.val = dst.val then st.stream.take count.toNat
                                else st.registers r}
      else none := by
  have hdst := UInt8.toNat_ofNat_of_lt' (n := dst.val) (by change dst.val < 256; omega)
  rw [execRead_eq_write _ _ _ _ _ _ _ _ (by rw [hdst]; omega) balance length]
  have size : min count.toNat st.stream.length ≤ 520 := by
    have := count.toNat_lt
    omega
  simp [Machine.write, hdst, dst.isLt, guard, size]

end RegScript.VM
