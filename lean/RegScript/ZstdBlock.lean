import RegScript.Zstd
import RegScript.ZstdOutput
import RegScript.ZstdSequences

/-! Block framing, entropy state and reconstruction for the compact
profile. A resident payload is the contents of one compressed block.
P2 keeps entropy state between blocks, even across raw and RLE blocks. -/
namespace RegScript.Zstd

open ZstdBounds (Sequence Block sequences block blocks blockLimit)

structure Readers where
  bits : ReadBits
  literals : ReadBits → ByteArray → Nat → Option Huffman →
    Option (ByteArray × Option Huffman × ByteArray)
  sequences : ReadBits → ByteArray → Nat → Nat → SeqState → Option (List Sequence × SeqState)
  copy : Copier

def executable : Readers := ⟨wordRead, readLiterals, readSequences, arrayCopy⟩
def nativeModel : Readers := ⟨wordRead, readLiterals, readSequences, bulkCopy⟩
def wire : Readers := ⟨bitRead, wireReadLiterals, wireReadSequences, wireCopy⟩

theorem executable_eq : executable = wire := by
  rw [executable, wire, wordRead_eq, readLiterals_eq, readSequences_eq, arrayCopy_eq]

theorem nativeModel_eq : nativeModel = wire := by
  rw [nativeModel, wire, wordRead_eq, readLiterals_eq, readSequences_eq, bulkCopy_eq]

structure Cursor where
  offset : Nat := 0
  tree : Option Huffman := none
  state : SeqState := initialSeq

structure Decoded where
  literals : Bytes
  steps : List Sequence
  last : Bool
  next : Cursor

def Decoded.trace (b : Decoded) : Block := ⟨b.literals.size, b.steps.length, b.steps⟩

def readBlock (r : Readers) (paged : Bool) (input : ByteArray) (c : Cursor) (limit : Nat) :
    Option Decoded := do
  let (last, kind, size, start) ← if paged then do
      let header ← le input c.offset 3
      let size := header / 8
      let kind := header / 2 % 4
      guard (kind ≠ 3 ∧ 0 < size ∧ size ≤ 16384)
      pure (header % 2 == 1, kind, size, c.offset + 3)
    else pure (true, 2, input.size, 0)
  let count := if kind = 1 then 1 else size
  let payload ← slice input start count
  let next := {c with offset := start + count}
  if kind = 2 then
    let (lit, tree, tail) ← r.literals r.bits payload limit c.tree
    let (steps, state) ← r.sequences r.bits tail lit.size limit c.state
    return ⟨lit.data, steps, last, {next with tree, state}⟩
  guard (size ≤ limit)
  if kind = 1 then
    let b ← payload[0]?
    return ⟨Array.replicate size b, [], last, next⟩
  return ⟨payload.data, [], last, next⟩

def render (copy : Copier) (pages : Placement) (lit out : Bytes) (i : Nat) :
    List Sequence → Option Bytes
  | [] => some (out ++ lit.extract i lit.size)
  | s :: rest => do
    let p := i + s.literals
    let made ← copy pages (out ++ lit.extract i p) s.distance s.length
    render copy pages lit made p rest

/-- Even with overlapping matches, an accepted sequence trace appends
exactly the number of bytes charged by the accounting model. -/
theorem render_size {pages lit out i steps result}
    (ok : render arrayCopy pages lit out i steps = some result)
    (window room : Nat)
    (done : (sequences window out.size (lit.size-i) room steps steps.length).complete) :
    result.size = out.size + (sequences window out.size (lit.size-i) room steps steps.length).written := by
  induction steps generalizing i out room with
  | nil =>
    simp [render] at ok
    subst result
    simp [sequences]
  | cons s rest ih =>
    simp only [render, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨made, copied, ok⟩ := ok
    have len := arrayCopy_size copied
    rw [Array.size_append, Array.size_extract] at len
    simp only [List.length_cons, sequences] at done ⊢
    split at done
    · contradiction
    · rename_i fits
      rw [if_neg fits]
      split at done
      · contradiction
      · rename_i dist
        rw [if_neg dist]
        have size : made.size = out.size + (s.literals + s.length) := by omega
        have left : lit.size - (i + s.literals) = lit.size - i - s.literals := by omega
        have step := ih ok (room - s.length) (by rw [size, left]; exact done)
        rw [step, size, left, Nat.add_assoc]

theorem block_size {pages out result} {b : Decoded}
    (ok : render arrayCopy pages b.literals out 0 b.steps = some result)
    (window limit : Nat) (done : (block window out.size limit b.trace).complete) :
    result.size = out.size + (block window out.size limit b.trace).written := by
  unfold block at done ⊢
  split at done
  · contradiction
  · rename_i fits
    rw [if_neg fits]
    exact render_size ok window (limit - b.literals.size) done

end RegScript.Zstd
