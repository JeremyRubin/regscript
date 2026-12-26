import ExecBankFrame
import SourceRegisterWorkspace
import CellWriteShadowData

/-! The three bank register readers use the same dirty bit, fixed-width
    shadow length table and payload offset, with different temporary registers. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {m : RAM} {pool reg len workspace width raw : Nat}

def dirty (m : RAM) (pool reg : Nat) := (readLE m 2 (pool+1874)).testBit reg

def selected (m : RAM) (pool workspace width reg : Nat) :=
  if dirty m pool reg then CellWrite.payload (pool+2376) reg
  else CellWrite.residentPtr workspace width reg

structure ShadowSlot (domain : Nat → Prop) (m : RAM) (pool reg len : Nat) : Prop where
  mapped : Mapped domain 8 (pool+1864)
  pointer : readLE m 8 (pool+1864) = pool+2376
  room : pool+2376+7830 ≤ 2^64
  lengths : Mapped domain 30 (pool+2376)
  size : readLE m 2 (pool+2376+2*reg) = len
  fits : len ≤ 520

def Slot (domain : Nat → Prop) (m : RAM) (pool workspace width reg len : Nat) :=
  if dirty m pool reg then ShadowSlot domain m pool reg len
  else readLE m 2 (workspace+1036+2*reg) = len ∧ len ≤ width

theorem dirtyMask (m : RAM) (pool : Nat) (idx : raw % 32 = reg) :
    rv.mask (rv.shift (readLE m 2 (pool+1874)) raw) 1 = (dirty m pool reg).toNat := by
  let flags := readLE m 2 (pool+1874)
  have bound : flags < 65536 := read_fits _ _ _
  have := Nat.shiftRight_le flags reg
  change (srlw flags raw &&& 1) = (flags.testBit reg).toNat
  rw [srlw, Nat.mod_eq_of_lt (show flags < 2^32 by omega),
    idx, sx, if_pos (by omega), Nat.and_one_is_mod]
  have bit := Nat.testBit_shiftRight (i := reg) (j := 0) flags
  rw [Nat.testBit_zero, Nat.add_zero] at bit
  rw [← bit]
  by_cases one : (flags >>> reg) % 2 = 1
  · rw [decide_eq_true one, one]; rfl
  rw [decide_eq_false one]; change _ = 0; omega

def shadowIndex (op : Alu) (ptr idx tmp : Nat) (w : Registers) (shadow : Nat) :=
  let t := put w ptr shadow
  let t := put t idx (op.left (t idx) 32)
  let t := put t 12 (op.right (t idx) 29)
  let t := put t 14 (op.right (t idx) 23)
  let t := put t tmp (op.plus (t 14) (t 12))
  let t := put t idx (op.right (t idx) 31)
  put t idx (op.plus (t ptr) (t idx))

def shadowValue (op : Alu) (ptr tmp size : Nat) (w : Registers) (len : Nat) :=
  let t := put w size len
  let t := put t ptr (op.plus (t ptr) (t tmp))
  put t ptr (op.plus (t ptr) 30)

theorem ShadowSlot.address (slot : ShadowSlot domain m pool reg len) (small : reg < 15) :
    rv.plus (rv.plus (pool+2376) (rv.right (rv.left reg 32) 31)) 0 = pool+2376+2*reg ∧
    rv.plus (rv.plus (pool+2376) (rv.plus (rv.right (rv.left reg 32) 23)
      (rv.right (rv.left reg 32) 29))) 30 = CellWrite.payload (pool+2376) reg := by
  have := slot.room
  have offset : rv.plus (rv.right (rv.left reg 32) 23)
      (rv.right (rv.left reg 32) 29) = 520 * reg := by
    simp only [rv, add, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show reg * 2^32 < 2^64 by omega)]
    omega
  rw [offset]
  simp only [CellWrite.payload, rv, add, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show reg * 2^32 < 2^64 by omega)]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
