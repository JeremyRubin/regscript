import SourceSlotRead
import SourceBankModel
import SourceBankCode

/-! Relate bank metadata and live values to the current pool.
  Unoccupied slots have no byte or length requirements. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
  {ord : Option Nat} {bank : ReleaseMachine.Bank} {st : ReleaseMachine.State}
variable {banks : List ReleaseMachine.Bank} {b : ReleaseDirectory.Bank}
  {row i : Nat}

structure Cells (domain : Nat → Prop) (m : RAM) (machine out row arena lengths : Nat)
    (bank : ReleaseMachine.Bank) (b : ReleaseDirectory.Bank) (first : Nat) : Prop where
  data : Row domain m row arena b first bank.values.length
  values : ∀ f xs, bank.values[f]? = some xs →
    let j := Deque.index first f b.capacity
    Stored domain m machine out lengths j (slotPtr arena b j) b xs

structure Banks (domain : Nat → Prop) (m : RAM) (v : Registers) (pool lengths arena : Nat)
    (banks : List ReleaseMachine.Bank) : Prop where
  pointer : readLE m 8 (v 10+352) = pool
  room : pool+1592 ≤ 2^64
  mapped : Mapped domain 1592 pool
  count : readLE m 4 (pool+1540) = banks.length
  bound : banks.length ≤ 64
  table : readLE m 8 (pool+1560) = lengths
  base : readLE m 8 (pool+1584) = arena
  cells : ∀ id bank, banks[id]? = some bank →
    ∃ b first, Cells domain m (v 10) (v 12) (pool+24 * id) arena lengths bank b first

def ReadySlot (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (m : RAM) (source row arena lengths forward : Nat) :=
  ∃ fuel w, Lookup v w row arena lengths forward ∧
    Link.AtPC text domain s fuel (source+93) w m

theorem Cells.read (cells : Cells domain m (v 10) (v 12) row arena lengths bank b first)
    (code : SlotCode (loadLinked text 0) source) (image : Link.Image text)
    (abi : Args v pc sel) (ready : ReadySlot text domain s v m source row arena lengths forward)
    (live : forward < bank.values.length) :
    Reads text domain s v pc m bank.values[forward]? := by
  obtain ⟨_, _, fields, hit⟩ := ready
  have stored := cells.values forward _ (List.getElem?_eq_getElem live)
  rw [List.getElem?_eq_getElem live]
  exact code.read image hit abi fields cells.data live stored

theorem rowOffset (small : id < 8) (room : pool+1592 ≤ 2^64) :
    rv.plus pool (rv.minus (rv.left id 5) (rv.left id 3)) = pool+24 * id := by
  simp only [rv, add, sub, slli, Nat.shiftLeft_eq]
  omega

private theorem invert (small : age < 2^64) : rv.xor age (2^64-1) = 2^64-1-age := by
  have eq := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNatLT age small))
  rw [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNatLT] at eq
  exact eq

theorem newest (small : count ≤ 520000) (live : age < count) :
    rv.plus count (rv.xor age (2^64-1)) = count-1-age := by
  rw [invert (by omega)]
  change (count+(2^64-1-age))%2^64 = _
  omega

theorem newestWord (small : count ≤ 520000) (live : age < count) :
    rv.addWord count (rv.xor age (2^64-1)) = count-1-age := by
  rw [invert (by omega)]
  change sx 32 ((count+(2^64-1-age))%2^32) = _
  rw [sx, if_pos (by omega)]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
