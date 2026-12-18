import RegScript.ZstdNativeOutput
import RegScript.ZstdNativeSequences
import RegScript.ZstdLiterals
import RegScript.ZstdDecode

/-! One iteration of z16.c's block loop. Decode sequence commands
directly into the running output. The returned Decoded block is an
observation of the iteration for comparison with the accounting trace. -/
namespace RegScript.Zstd.Native

open RestrictedC

private abbrev Descriptor := Bool × Nat × Nat × Nat

/-- A null tape selects the headerless resident block. -/
private def descriptor (paged : Bool) (input : ByteArray) (c : Cursor) : Option Descriptor := do
  if !paged then return (true, blockProgram.compressed, input.size, 0)
  let (_, start) ← take input c.offset blockProgram.headerBytes
  let (last, kind, size) := blockProgram.fields (header input c.offset)
  guard (kind ≠ blockProgram.invalid ∧ size ≠ 0 ∧ size ≤ window)
  return (last, kind, size, start)

private theorem descriptor_eq (paged : Bool) (input : ByteArray) (c : Cursor) :
    descriptor paged input c =
      (if paged then do
        let h ← le input c.offset 3
        let size := h / 8
        let kind := h / 2 % 4
        guard (kind ≠ 3 ∧ 0 < size ∧ size ≤ 16384)
        pure (h % 2 == 1, kind, size, c.offset + 3)
      else pure (true, 2, input.size, 0)) := by
  cases paged with
  | false => rfl
  | true =>
    have kind (h : Nat) : h &&& 3 = h % 4 := Nat.and_two_pow_sub_one_eq_mod h 2
    have flag (h : Nat) : h &&& 1 = h % 2 := Nat.and_two_pow_sub_one_eq_mod _ 1
    by_cases room : c.offset + 3 ≤ input.size
    · have fits : ¬3 > input.size - c.offset := by omega
      simp [descriptor, blockProgram, BlockProgram.fields, take, fits, le, guard, room,
        kind, flag, header_eq, Nat.shiftRight_eq_div_pow, Nat.pos_iff_ne_zero]
      rfl
    · have no : 3 > input.size - c.offset := by omega
      simp [descriptor, blockProgram, BlockProgram.fields, take, no, le, guard, room]
      rfl

private def payloadBytes (input : ByteArray) (start count : Nat) : Option ByteArray := do
  guard (start ≤ input.size)
  return (← take input start count).1

private theorem payloadBytes_eq : payloadBytes = slice := by
  funext input start count
  by_cases valid : start ≤ input.size
  · simp [payloadBytes, guard, valid, take_eq _ _ valid]
    cases slice input start count <;> rfl
  · simp [payloadBytes, slice, guard, valid, show ¬ start + count ≤ input.size by omega]; rfl

/-- The user of the native loop sees only the final output on success.
The trace records the exact literal and sequence counts for the proof. -/
def step (pages : Placement) (input : ByteArray) (c : Cursor) (out : Bytes) (limit : Nat) :
    Option (Decoded × Bytes) := do
  let (last, kind, n, start) ← descriptor pages.isSome input c
  let count := blockProgram.bytes kind n
  let data ← payloadBytes input start count
  let next := {c with offset := start + count}
  if kind = blockProgram.compressed then
    let (lit, tree, tail) ← nativeReadLiterals data limit c.tree
    let (steps, state, made) ← nativeSequencesWith ownerCopy pages out lit tail limit c.state
    return (⟨lit.data, steps, last, {next with tree, state}⟩, made)
  guard (n ≤ limit)
  let lit ← if kind = blockProgram.repeatByte then do
    pure (Array.replicate n (← data[0]?))
  else pure data.data
  return (⟨lit, [], last, next⟩, emit out lit 0 lit.size)

private theorem onBranch (p : Prop) [Decidable p] (x y : Option α) (f : α → Option β) :
    (if p then x else y).bind f = if p then x.bind f else y.bind f := by
  split <;> rfl

theorem step_eq (pages : Placement) (input : ByteArray) (c : Cursor) (out : Bytes) (limit : Nat) :
    step pages input c out limit = (do
      let b ← readBlock nativeModel pages.isSome input c limit
      let made ← render bulkCopy pages b.literals out 0 b.steps
      return (b, made)) := by
  simp only [step, BlockProgram.bytes, blockProgram, readBlock, descriptor_eq, payloadBytes_eq, nativeModel,
    nativeReadLiterals_eq, ownerCopy_eq, nativeSequences_eq, emit_all, bind, Option.bind_assoc,
    onBranch, pure, Option.bind_some, render, Array.extract_size]
  rfl

private theorem plain_size {paged input c last kind n start}
    (ok : descriptor paged input c = some (last, kind, n, start)) (plain : kind ≠ 2) :
    0 < n := by
  cases paged with
  | false =>
    simp [descriptor] at ok
    exact absurd ok.2.1.symm plain
  | true =>
    simp [descriptor, guard, Option.bind_eq_some_iff] at ok
    grind

private theorem raw_complete (lit out : Bytes) (last : Bool) (next : Cursor)
    (w limit : Nat) (positive : 0 < lit.size) (fits : lit.size ≤ limit) :
    let r := ZstdBounds.block w out.size limit (Decoded.mk lit [] last next).trace
    r.complete ∧ (emit out lit 0 lit.size).size = out.size + r.written := by
  simp [Decoded.trace, ZstdBounds.block, ZstdBounds.sequences, emit_all,
    Nat.not_lt.mpr fits, Nat.ne_of_gt positive]

theorem step_complete {pages input c out limit b made}
    (ok : step pages input c out limit = some (b, made))
    (w : Nat) (valid : if pages.isSome then w = 16384 else out.size + limit ≤ w) :
    let r := ZstdBounds.block w out.size limit b.trace
    r.complete ∧ made.size = out.size + r.written := by
  simp only [step, BlockProgram.bytes, blockProgram, ownerCopy_eq, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨last, kind, n, start⟩, desc, data, bytes, res⟩ := ok
  split at res
  · simp [Option.bind_eq_some_iff] at res
    obtain ⟨lit, tree, tail, _, steps, state, done, rfl⟩ := res
    simpa [Decoded.trace] using nativeSequences_complete done w valid
  · rename_i plain
    have pos := plain_size desc plain
    simp [guard, Option.bind_eq_some_iff] at res
    obtain ⟨fits, res⟩ := res
    split at res
    · rename_i repeated
      simp [Option.bind_eq_some_iff] at res
      obtain ⟨byte, _, rfl, rfl⟩ := res
      simpa [repeated] using raw_complete (Array.replicate n byte) out last {c with offset := start + 1}
        w limit (by simpa) (by simpa)
    · rename_i raw
      simp [raw] at bytes
      simp at res
      obtain ⟨rfl, rfl⟩ := res
      have size : data.size = n := by
        rw [payloadBytes_eq] at bytes
        simp [slice, guard, Option.bind_eq_some_iff] at bytes
        obtain ⟨_, rfl⟩ := bytes
        rw [ByteArray.size_extract]
        omega
      apply raw_complete <;> simpa [size]

end RegScript.Zstd.Native
