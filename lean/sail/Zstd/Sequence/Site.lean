import Zstd.Build.Return
import Zstd.Build.DefaultFrame
import ZstdTableSymbol

/-! Common call boundary for the linked sequence_table routine.
    The input structure lives in the caller's stack. The frame,
    workspace and original input live above it. Only the empty-history
    repeat arm needs a zero availability byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

def capacity (i : Nat) := 4 * 2^maxLog i
def source (w : Registers) (m : RAM) := readLE m 8 (w 11)

structure Site (domain : Nat → Prop) (w : Registers) (m : RAM) (input : ByteArray) : Prop where
  regs : ∀ i, w i < 2^64
  index : w 13 < 3
  room : 320 ≤ w 2
  stack : Mapped domain 320 (w 2-320)
  rom : Link.Rodata domain dataAddress rodata m
  below : dataAddress+rodata.length ≤ w 2-320
  above : w 2 ≤ w 11
  cursor : Mapped domain 16 (w 11)
  frame : w 11+16 ≤ w 10
  header : Mapped domain 37 (w 10)
  fresh : w 14 = 3 → readLE m 1 (w 10+36) = 0
  work : w 10+37 ≤ w 12
  table : Mapped domain (capacity (w 13)) (w 12)
  dest : w 12+capacity (w 13)+3 < 2^64
  data : w 10+37 ≤ source w m
  len : readLE m 8 (w 11+8) = input.size
  fits : source w m + input.size < 2^64
  mapped : Mapped domain input.size (source w m)
  separate : w 12+capacity (w 13) ≤ source w m ∨ source w m + input.size ≤ w 12
  bytes : ∀ i, i < input.size → (m (source w m + i)).toNat = Zstd.byteAt input i

def Kept (w : Registers) (m z : RAM) : Prop :=
  ∀ i, (i < w 2-320 ∨ w 2 ≤ i) → (i < w 11 ∨ w 11+16 ≤ i) →
    (i < logAddress w ∨ logAddress w+4 ≤ i) →
    (i < w 12 ∨ w 12 + capacity (w 13) ≤ i) → z i = m i

def Result (domain : Nat → Prop) (w : Registers) (m : RAM) (pc : Nat) (input : ByteArray)
    (decoded : Option (Zstd.Table × ByteArray)) (s : Cpu) : Prop :=
  ∃ n r z, Preserved w r ∧ Link.AtPC text domain s n pc r z ∧ Kept w m z ∧
    match decoded with
    | none => r 10 = 0
    | some (table,rest) => r 10 = 1 ∧ Build.TableAt (w 12) z table ∧
        readLE z 4 (logAddress w) = table.log ∧ table.log ≤ maxLog (w 13) ∧
        rest.size ≤ input.size ∧ rest = input.extract (input.size-rest.size) input.size ∧
        readLE z 8 (w 11) = source w m + input.size - rest.size ∧
        readLE z 8 (w 11+8) = rest.size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
