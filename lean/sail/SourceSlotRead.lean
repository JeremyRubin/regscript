import SourceSlotWidth

/-! The three supported layouts yield a borrowed span for the
  same logical element. Only its bytes must survive the output stores. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {width : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
variable {b : ReleaseDirectory.Bank} {row index : Nat}

inductive Stored (domain : Nat → Prop) (m : RAM) (machine out lengths index p : Nat)
    (b : ReleaseDirectory.Bank) (bs : List UInt8) : Prop
  | table (present : lengths ≠ 0) (room : lengths + 2 * index+2 ≤ 2^64)
      (mapped : Mapped domain 2 (lengths + 2 * index))
      (size : readLE m 2 (lengths + 2 * index) = bs.length)
      (input : Borrow domain m p bs) (away : p+bs.length ≤ out ∨ out+16 ≤ p)
      (clear : MeterClear machine p bs.length)
  | fixed (absent : lengths = 0) (fixed : b.stride = b.width) (size : b.width = bs.length)
      (input : Borrow domain m p bs) (away : p+bs.length ≤ out ∨ out+16 ≤ p)
      (clear : MeterClear machine p bs.length)
  | prefixed (absent : lengths = 0) (variableWidth : b.stride ≠ b.width)
      (mapped : Mapped domain 2 p) (size : readLE m 2 p = bs.length)
      (input : Borrow domain m (p+2) bs) (away : p+2+bs.length ≤ out ∨ out+16 ≤ p+2)
      (clear : MeterClear machine (p+2) bs.length)

theorem SlotCode.read (code : SlotCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+93) w m) (abi : Args v pc sel)
    (fields : Lookup v w row arena lengths forward)
    (data : Row domain m row arena b first count) (live : forward < count)
    (stored : let i := Deque.index first forward b.capacity
              Stored domain m (v 10) (v 12) lengths i (slotPtr arena b i) b bs) :
    Reads text domain s v pc m (some bs) := by
  obtain ⟨t, located, ready⟩ := code.locate image hit fields data live
  cases stored with
  | table present room mapped size input away clear =>
    rw [if_neg present] at ready
    have small := Nat.lt_of_lt_of_le
      (wrapped.small data.cursor (Nat.lt_of_lt_of_le live data.live)) data.small
    exact (code.defaultLength image ready located small room mapped size).finish code image abi input away clear
  | fixed absent fixed size input away clear =>
    subst lengths
    rw [if_pos rfl] at ready
    have found := code.declared image ready located data
    rw [if_pos fixed, size] at found
    exact found.finish code image abi input away clear
  | prefixed absent variableWidth mapped size input away clear =>
    subst lengths
    rw [if_pos rfl] at ready
    have short := code.declared image ready located data
    rw [if_neg variableWidth] at short
    obtain ⟨_, saved, dest, ptr, next⟩ := short
    have := input.room
    exact (code.prefixed image next saved dest ptr (by omega) mapped size).finish
      code image abi input away clear

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
