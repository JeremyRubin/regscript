import Zstd.Huffman.EmitAdvance
import Zstd.Huffman.EmitAdvanceDispatch
import Zstd.Huffman.EmitGroups

/-! One visit to a literal stream. A request may stop inside this
    stream, end exactly at the boundary, or require more streams. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

structure PartSpace (domain : Nat → Prop) (u : Registers) (m : RAM)
    (work base : Nat) (input : ByteArray) (idx left n : Nat) : Prop where
  span : OutputSpan domain (u 18) work (u 10) n
  source : readLE m 8 (u 9+16 * idx+16) = base
  endPtr : base + input.size < 2^64
  bytes : Mapped domain input.size base
  data : ∀ i < input.size, (m (base + i)).toNat = Zstd.byteAt input i
  bound : left ≤ 8 * input.size
  frameAway : u 9+92 ≤ u 18 ∨ u 18+12 ≤ u 9
  tableAway : u 9+92 ≤ work+5120 ∨ work+9216 ≤ u 9
  inputAway : u 9+92 ≤ base ∨ base + input.size ≤ u 9
  outputAway : u 9+92 ≤ u 10 ∨ u 10+n ≤ u 9
  separate : base + input.size ≤ u 10 ∨ u 10+n ≤ base

def partRead (lookup : Nat → Option Zstd.Code) (log : Nat) (input : ByteArray)
    (left : Nat) (old : ByteArray) (count available : Nat) : Option (Nat × ByteArray) := do
  let n := min count available
  let result ← Zstd.scalar lookup log input left old n
  if available-n = 0 ∧ result.1 ≠ 0 then none else some result

def PartKept (u v : Registers) :=
  ∀ i, i ∉ [5,6,7,8,10,15,16,17,19,20,28,29,30,31] → v i = u i

def PartOutside (u : Registers) (m a : RAM) (idx n : Nat) :=
  ∀ i, (i < u 10 ∨ u 10+n ≤ i) → (i < u 9+12 ∨ u 9+16 ≤ i) →
    (i < u 9+16 * idx+24 ∨ u 9+16 * idx+28 ≤ i) →
    (i < u 9+80 ∨ u 9+84 ≤ i) → (i < u 9+88 ∨ u 9+92 ≤ i) → a i = m i

def nextAvailable (total segment available : Nat) :=
  if available = 0 then min segment total else available

structure PartDone (u v : Registers) (m a : RAM) (old output : ByteArray)
    (idx total segment available left n next : Nat) : Prop where
  kept : PartKept u v
  success : v 20 = 1
  request : v 8 = u 8-n
  dst : v 10 = u 10+n
  avail : v 17 = nextAvailable (total-n) segment (available-n)
  index : readLE a 4 (u 9+80) = if available-n = 0 then idx+1 else idx
  count : readLE a 4 (u 9+12) = total-n
  length : readLE a 4 (u 9+84) = segment
  capacity : readLE a 4 (u 9+88) = nextAvailable (total-n) segment (available-n)
  residual : readLE a 4 (u 9+16 * idx+24) = next
  bounded : next ≤ left
  appended : Appended old output a (u 10) n
  outside : PartOutside u m a idx n

def PartResult (domain : Nat → Prop) (u : Registers) (m : RAM) (s : Cpu)
    (old : ByteArray) (idx total segment available left : Nat)
    (out : Option (Nat × ByteArray)) : Prop :=
  let n := min (u 8) available
  match out with
  | none => ∃ k v a, PartKept u v ∧ v 20 = 0 ∧ PartOutside u m a idx n ∧
      Link.AtPC Verifier.text domain s k (ZstdPC.emit+360) v a
  | some (next,output) => ∃ k v a, PartDone u v m a old output idx total segment available left n next ∧
      Link.AtPC Verifier.text domain s k (if u 8 = n then ZstdPC.emit+360 else ZstdPC.emit+249) v a

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
