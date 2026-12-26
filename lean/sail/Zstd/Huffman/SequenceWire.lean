import Zstd.Huffman.SequenceState

/-! The byte-level sequence prefix stops immediately before the first
    table. A zero count byte selects the literal-only path, but an
    extended encoding of zero must fail the ordinary count check. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def readCount (input : ByteArray) (head : Nat) : Option (Nat × Nat) :=
  if head < 128 then pure (head, 1)
  else if head = 255 then do pure (32512 + (← Zstd.le input 1 2), 3)
  else do pure ((head - 128) * 256 + (← Zstd.le input 1 1), 2)

def introHeader (input : ByteArray) (room : Nat) : Option (Nat × Nat × ByteArray) := do
  let head ← Zstd.le input 0 1
  let (count,pos) ← readCount input head
  guard (0 < count ∧ count ≤ room/3)
  let modes ← Zstd.le input pos 1
  guard (modes%4 = 0)
  return (count,modes,input.extract (pos+1) input.size)

def header (input : ByteArray) (n limit : Nat) : Option (Option (Nat × Nat × ByteArray)) := do
  guard (n ≤ limit)
  let head ← Zstd.le input 0 1
  if head = 0 then
    guard (input.size = 1 ∧ 0 < n)
    return none
  return some (← introHeader input (limit-n))

abbrev Bad (input : ByteArray) (room : Nat) :=
  input.size ≤ width input ∨ number input = 0 ∨ room/3 < number input ∨ mode input%4 ≠ 0

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u v t r : Registers}
  {a : RAM} {input : ByteArray} {base n count start table emit fuel : Nat}

theorem number.bound (input : ByteArray) : number input < 98048 := by
  have a : Zstd.byteAt input 0 < 256 := UInt8.toNat_lt _
  have b : Zstd.byteAt input 1 < 256 := UInt8.toNat_lt _
  have c : Zstd.byteAt input 2 < 256 := UInt8.toNat_lt _
  simp only [number,Zstd.little,Nat.reduceAdd]
  split <;> try split
  all_goals omega

theorem readCount.eq (live : 0 < input.size) :
    readCount input (Zstd.byteAt input 0) =
      if input.size < width input then none else some (number input,width input) := by
  simp only [readCount,width,number]
  split
  · rw [if_neg (by omega)]; rfl
  split
  · by_cases room : 3 ≤ input.size
    · rw [if_neg (by omega)]
      simp [Zstd.le,guard,room]
    rw [if_pos (by omega)]
    rw [Zstd.le,guard,if_neg (by omega)]; rfl
  by_cases room : 2 ≤ input.size
  · rw [if_neg (by omega)]
    simp [Zstd.le,guard,room,Zstd.little]
  rw [if_pos (by omega)]
  rw [Zstd.le,guard,if_neg (by omega)]; rfl

private theorem firstByte (live : 0 < input.size) :
    Zstd.le input 0 1 = some (Zstd.byteAt input 0) := by
  simp [Zstd.le,Zstd.little,guard,show 1 ≤ input.size from live]

theorem introHeader.eq (live : 0 < input.size) (room : Nat) :
    introHeader input room =
      if Bad input room then none else some (number input,mode input,suffix input) := by
  rw [introHeader,firstByte live]
  simp only [readCount.eq live,bind,Option.bind_some]
  unfold Bad mode suffix
  split
  · rw [if_pos (by omega)]; rfl
  simp only [Zstd.le,guard,bind,pure,Option.bind_some,Zstd.little,Nat.mul_zero,Nat.add_zero]
  split
  · simp only [Option.bind_some]
    split
    · simp only [Option.bind_some]
      split
      · rw [if_neg (by omega)]; rfl
      rw [if_pos (by omega)]; rfl
    rw [if_pos (by omega)]; rfl
  rw [if_pos (show input.size ≤ width input ∨ number input = 0 ∨ room/3 < number input ∨
    Zstd.byteAt input (width input)%4 ≠ 0 by omega)]
  rfl

theorem header.eq (within : n ≤ u 14) :
    header input n (u 14) =
      if input.size = 0 then none
      else if Zstd.byteAt input 0 = 0 then
        if input.size = 1 ∧ 0 < n then some none else none
      else (introHeader input (u 14-n)).map some := by
  by_cases empty : input.size = 0
  · rw [header,guard,if_pos within,Zstd.le,guard,if_neg (by omega),if_pos empty]; rfl
  simp only [header,guard,within,if_true,if_neg empty,firstByte (by omega : 0 < input.size),
    pure,bind,Option.bind_some]
  split
  · split <;> rfl
  cases introHeader input (u 14-n) <;> rfl


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
