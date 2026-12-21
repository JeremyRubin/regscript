import RegScript.RV.Emit.Model
import RegScript.RV.Emit.Return
import RegScript.RV.Copy.Wire

namespace RegScript.RVEmitLiterals
open RV64 Zstd Zstd.LiteralSource
open RVCopyLiterals (Appended PlainAt Host loaded_wire Lane TableMemory Cursors marker drain_marker)

set_option maxRecDepth 16384

variable {payload tail : ByteArray} {limit : Nat} {prior : Option Huffman}

/-- Emit a nonempty parsed literal section into contiguous output
starting at zero. The frame and header readers remain separate. -/
theorem drive_wire_plain {host : Host} {r : Registers} {m : RAM}
    {f out lit base n src offset : Nat}
    (parsed : LiteralSource.load payload limit prior =
      some ([⟨.plain payload offset, n⟩], prior, tail))
    (valid : host.Valid (r 1)) (h : Input r m f out lit base 0 n n src 0)
    (fits : src+n < 2^64) (apart : n ≠ 1 → base+n ≤ src ∨ src+n ≤ base)
    (away : src+n ≤ f ∨ f+112 ≤ src) (stable : src+n ≤ out+8 ∨ out+12 ≤ src)
    (backed : PlainAt m src payload offset n) :
    let run := serve host 22 ((linked emitLiteralsBytes 57 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 4 (out+8) = n ∧ readLE run.2 4 (lit+12) = 0 ∧
      ∃ output, wireReadLiterals bitRead payload limit prior = some (output, prior, tail) ∧
        Appended .empty output run.2 base n := by
  refine (drive_plain .empty valid h fits apart away stable backed).imp_right ?_
  rintro ⟨pos, _, count, output, spec, bytes⟩
  refine ⟨pos.trans (Nat.zero_add n), count.trans (Nat.sub_self n), output, ?_, bytes⟩
  rw [loaded_wire parsed, drain, spec]
  rfl

theorem drive_wire_repeated {host : Host} {r : Registers} {m : RAM}
    {f out lit base n src : Nat}
    (parsed : LiteralSource.load payload limit prior =
      some ([⟨.repeated (m src), n⟩], prior, tail))
    (valid : host.Valid (r 1)) (h : Input r m f out lit base 0 n n src 1)
    (away : src < f ∨ f+112 ≤ src) (stable : src < out+8 ∨ out+12 ≤ src) :
    let run := serve host 20 ((linked emitLiteralsBytes 37 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 4 (out+8) = n ∧ readLE run.2 4 (lit+12) = 0 ∧
      ∃ output, wireReadLiterals bitRead payload limit prior = some (output, prior, tail) ∧
        Appended .empty output run.2 base n := by
  refine (drive_repeated .empty valid h away stable).imp_right ?_
  rintro ⟨pos, _, count, output, spec, bytes⟩
  refine ⟨pos.trans (Nat.zero_add n), count.trans (Nat.sub_self n), output, ?_, bytes⟩
  rw [loaded_wire parsed, drain, spec]
  rfl

/-- A full nonempty coded section, including the optional validated
zero-symbol final stream. Bit failures leave the pre-advanced position. -/
theorem drive_wire_coded {r : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {sp out lit base n kind work stream avail segment : Nat} (endStream : Option ByteArray)
    (parsed : LiteralSource.load payload limit prior =
      some (ls.map (Lane.literal tree) ++ marker tree endStream, some tree, tail))
    (h : CodedInput r m sp out lit base 0 n kind work ls)
    (table : TableMemory m tree (r 10) work)
    (cursors : Cursors m sp lit base n segment stream n avail ls)
    (total : n < 2^31) (width : segment < 2^31) (compressed : kind = 2 ∨ kind = 3)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = n)
    (segmentAt : readLE m 4 (lit+84) = segment) (availAt : readLE m 4 (lit+88) = avail) :
    let run := (linked emitLiteralsBytes (16+174*n+37) r).drive m
    readLE run.2 4 (out+8) = n ∧
      match wireReadLiterals bitRead payload limit prior with
      | none => Returned r 0 run.1
      | some (output, next, rest) => Returned r 1 run.1 ∧ next = some tree ∧ rest = tail ∧
          readLE run.2 4 (lit+12) = 0 ∧ Appended .empty output run.2 base n := by
  obtain ⟨pos, _, _, result⟩ := drive_coded .empty h table cursors (Nat.le_refl _)
    total width compressed streamAt leftAt segmentAt availAt
  dsimp only
  refine ⟨pos.trans (Nat.zero_add _), ?_⟩
  rw [loaded_wire parsed, drain_marker table.filled,
    ← copy_drain .empty n _ (by rw [cursors.remaining]; exact Nat.le_refl _)]
  cases decoded : LiteralSource.copy .empty n (ls.map (Lane.literal tree)) with
  | none =>
    rw [decoded] at result
    exact result
  | some pair =>
    obtain ⟨output, rest⟩ := pair
    rw [decoded, Nat.sub_self] at result
    obtain ⟨done, count, written, lanes, _, _, eq, fresh, _⟩ := result
    rw [fresh.exhausted] at eq
    rw [eq]
    exact ⟨done, rfl, rfl, count, written⟩

end RegScript.RVEmitLiterals
