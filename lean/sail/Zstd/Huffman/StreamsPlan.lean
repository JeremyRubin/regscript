import Zstd.Huffman.StreamsBits

/-! Each length in the jump table is checked against the remaining
    payload before its cursor can be started. The fourth stream is
    delimited by the end of the payload. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def lastRAM (v : Registers) (a : RAM) (input : ByteArray) (off : Nat) : Option RAM :=
  let n := input.size-off
  if n = 0 ∨ Zstd.byteAt input (off+(n-1)) = 0 then none
  else
    let left := budget input off n
    if 3*((v 8+3)/4) < v 8 ∨ left = 0 then some (cursor v a 160 off left) else none

def partRAM (v : Registers) (a : RAM) (input : ByteArray) (slot off n : Nat)
    (next : RAM → Nat → Option RAM) : Option RAM :=
  if input.size-off < n ∨ n = 0 then none
  else if Zstd.byteAt input (off+(n-1)) = 0 then none
  else next (cursor v a slot off (budget input off n)) (off+n)

def thirdRAM (v : Registers) (a : RAM) (input : ByteArray) (off : Nat) :=
  partRAM v a input 144 off (Zstd.little input 4 2) (fun b p => lastRAM v b input p)

def secondRAM (v : Registers) (a : RAM) (input : ByteArray) (off : Nat) :=
  partRAM v a input 128 off (Zstd.little input 2 2) (fun b p => thirdRAM v b input p)

def fourRAM (v : Registers) (m : RAM) (input : ByteArray) : Option RAM :=
  if v 8 < 6 ∨ input.size < 6 then none
  else partRAM v (setup v m ((v 8+3)/4)) input 112 6 (Zstd.little input 0 2)
    (fun b p => secondRAM v b input p)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

theorem partRAM.eq {off n slot : Nat} (fits : off ≤ input.size) (next : RAM → Nat → Option RAM) :
    partRAM v a input slot off n next = (do
      let part ← Zstd.slice input off n
      let left ← Zstd.startBits part
      next (cursor v a slot off left) (off+n)) := by
  by_cases room : off+n ≤ input.size
  · simp only [Zstd.slice,guard,if_pos room,pure,bind,Option.bind_some,sliceBits room,
      partRAM,markerBits]
    split <;> split <;> first | rfl | omega | split <;> first | rfl | omega
  simp only [Zstd.slice,guard,if_neg room,pure,bind,partRAM,
    if_pos (show input.size-off < n ∨ n = 0 from .inl (by omega))]
  rfl

theorem lastRAM.eq {off : Nat} (fits : off ≤ input.size) :
    lastRAM v a input off = (do
      let left ← Zstd.startBits (input.extract off input.size)
      guard (3*((v 8+3)/4) < v 8 ∨ left = 0)
      return cursor v a 160 off left) := by
  have read := sliceBits (input := input) (off := off) (n := input.size-off) (by omega)
  rw [Nat.add_sub_of_le fits] at read
  rw [read,lastRAM,markerBits]
  split
  · rfl
  simp only [guard,pure,bind,Option.bind_some]
  split <;> rfl


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
