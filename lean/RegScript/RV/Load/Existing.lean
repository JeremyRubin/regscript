import RegScript.RV.Load.Parsed
import RegScript.RV.Load.ReuseLoaded

namespace RegScript.RVReadLiterals
open RV64 Zstd Zstd.LiteralSource RVEmitLiterals
open RVCopyLiterals (TableMemory PlainAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

/-- The three literal kinds that leave the entropy tree unchanged.
A flat section needs no Huffman table. A reuse attempt without a
prior tree must encounter the zero log in the frame. -/
theorem drive_existing_load {r : Registers} {m : RAM} {f src sp out base cap work : Nat}
    (input : ByteArray) (prior : Option Huffman)
    (layout : Layout r f src input.size) (room : StreamRoom r f src input.size)
    (stable : StableSpan sp out src input.size)
    (buffer : src+input.size ≤ base ∨ base+cap ≤ src)
    (present : ∀ tree, prior = some tree →
      ReuseArea r f src input.size sp out base cap work ∧ TableMemory m tree (r 10) work)
    (absent : byteAt input 0 % 4 = 3 → prior = none → FrameLog r m f 0)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (mode : byteAt input 0 % 4 ≠ 2) :
    let run := (linked readLiteralsBytes 285 r).drive m
    match LiteralSource.load input (r 12) prior with
    | none => Returned r 0 run.1
    | some (ss, next, tail) =>
      Returned r 1 run.1 ∧ next = prior ∧ LoaderWrites r f m run.2 ∧
      readLE run.2 8 (r 11+8) = tail.size ∧
      PlainAt run.2 (readLE run.2 8 (r 11)) tail 0 tail.size ∧
      ∃ active suffix, ss = active ++ suffix ∧ EndStream prior suffix ∧
        Loaded run.2 sp out (r 13) base cap (r 10) (remaining active) active ∧
        remaining active ≤ r 12 := by
  intro run
  unfold run
  by_cases raw : byteAt input 0 % 4 ≤ 1
  · have flat := drive_flat_load 214 (r 10) input prior layout length pointer data
      stable buffer room.source raw
    dsimp only at flat
    rw [show 214+71 = 285 by decide] at flat
    generalize (linked readLiteralsBytes 285 r).drive m = result at flat ⊢
    cases parsed : LiteralSource.load input (r 12) prior with
    | none =>
      rw [parsed] at flat
      exact flat
    | some triple =>
      obtain ⟨ss, next, tail⟩ := triple
      rw [parsed] at flat
      obtain ⟨ret, same, writes, bound, streams, left, unread⟩ := flat
      exact ⟨ret, same, writes, left, unread, ss, [], (List.append_nil _).symm, .empty,
        streams, bound⟩
  have reuse : byteAt input 0 % 4 = 3 := by omega
  cases prior with
  | none =>
    have rejected := drive_tree_error 200 input none layout length pointer data
      (.inr ⟨reuse, rfl, absent reuse rfl⟩)
    rw [show 200+85 = 285 by decide] at rejected
    generalize (linked readLiteralsBytes 285 r).drive m = result at rejected ⊢
    rw [rejected.1]
    exact rejected.2
  | some tree =>
    obtain ⟨area, table⟩ := present tree rfl
    have loaded := drive_reuse_load 0 input tree layout room area table length pointer data reuse
    dsimp only at loaded
    rw [show 0+285 = 285 by decide] at loaded
    generalize (linked readLiteralsBytes 285 r).drive m = result at loaded ⊢
    cases parsed : LiteralSource.load input (r 12) (some tree) with
    | none =>
      rw [parsed] at loaded
      exact loaded
    | some triple =>
      obtain ⟨ss, next, tail⟩ := triple
      rw [parsed] at loaded
      obtain ⟨ret, same, writes, left, unread, live, suffix, split, checked, streams, _, bound⟩ :=
        loaded
      exact ⟨ret, same, writes, left, unread, live, suffix, split, checked, streams, bound⟩

end RegScript.RVReadLiterals
