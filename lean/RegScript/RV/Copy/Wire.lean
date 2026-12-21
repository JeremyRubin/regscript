import RegScript.RV.Copy.Drain
import RegScript.RV.Copy.Model

namespace RegScript.RVCopyLiterals
open RV64 Zstd Zstd.LiteralSource

set_option maxRecDepth 8192

variable {payload tail : ByteArray} {limit : Nat} {prior : Option Huffman}

/-- The front end has parsed the literal header, stream lengths and
entropy tree. Only the literal copy is executed by the RV64 proofs. -/
theorem loaded_wire {ss : List Segment} {next : Option Huffman}
    (parsed : LiteralSource.load payload limit prior = some (ss, next, tail)) :
    wireReadLiterals bitRead payload limit prior =
      (drain .empty ss).map fun output => (output, next, tail) := by
  rw [← readLiterals_eq, ← wordRead_eq, ← eager_eq, eager, parsed]
  simp only [bind, pure, Option.bind_some]
  cases drain .empty ss <;> rfl

/-- For four streams the last one can have zero symbols. The loader
has already checked its marker, so the machine needs no further read. -/
def marker (tree : Huffman) : Option ByteArray → List Segment
  | none => []
  | some input => [⟨.coded (prepareTable tree.runs) tree.log input 0, 0⟩]

theorem drain_marker {tree : Huffman} (filled : Filled tree)
    (endStream : Option ByteArray) (ss : List Segment) (old : ByteArray) :
    drain old (ss ++ marker tree endStream) = drain old ss := by
  induction ss generalizing old with
  | nil =>
    cases endStream with
    | none => rfl
    | some input =>
      simp [marker, drain, LiteralSource.read, guard, filled.1, grouped_eq _ _ _ _ _ _ filled.1,
        scalar, finished]
  | cons head rest ih =>
    simp only [List.cons_append, drain, ih]

theorem drive_wire_plain {host : Host} {r : Registers} {m : RAM}
    {f lit dst n src offset : Nat}
    (parsed : LiteralSource.load payload limit prior =
      some ([⟨.plain payload offset, n⟩], prior, tail))
    (valid : host.Valid (r 1)) (h : Input r m f lit dst n n src 0)
    (fits : src+n < 2^64) (apart : n ≠ 1 → dst+n ≤ src ∨ src+n ≤ dst)
    (away : src+n ≤ f ∨ f+64 ≤ src) (backed : PlainAt m src payload offset n) :
    let run := serve host (r 1) ((linked copyLiteralsBytes 35 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 4 (lit+12) = 0 ∧
      ∃ output, wireReadLiterals bitRead payload limit prior = some (output, prior, tail) ∧
        Appended .empty output run.2 dst n := by
  refine (drive_plain .empty valid h fits apart away backed).imp_right ?_
  rintro ⟨_, count, output, spec, bytes⟩
  refine ⟨count.trans (Nat.sub_self n), output, ?_, bytes⟩
  rw [loaded_wire parsed, drain, spec]
  rfl

theorem drive_wire_repeated {host : Host} {r : Registers} {m : RAM}
    {f lit dst n src : Nat}
    (parsed : LiteralSource.load payload limit prior =
      some ([⟨.repeated (m src), n⟩], prior, tail))
    (valid : host.Valid (r 1)) (h : Input r m f lit dst n n src 1)
    (away : src < f ∨ f+64 ≤ src) :
    let run := serve host (r 1) ((linked copyLiteralsBytes 23 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 4 (lit+12) = 0 ∧
      ∃ output, wireReadLiterals bitRead payload limit prior = some (output, prior, tail) ∧
        Appended .empty output run.2 dst n := by
  refine (drive_repeated .empty valid h away).imp_right ?_
  rintro ⟨_, count, output, spec, bytes⟩
  refine ⟨count.trans (Nat.sub_self n), output, ?_, bytes⟩
  rw [loaded_wire parsed, drain, spec]
  rfl

theorem drive_wire_coded {r : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {sp f work lit dst stream avail segment left kind : Nat}
    (ns : List Nat) (endStream : Option ByteArray)
    (parsed : LiteralSource.load payload limit prior =
      some (ls.map (Lane.literal tree) ++ marker tree endStream, some tree, tail))
    (stack : Stack r sp) (layout : Layout sp lit f work dst left)
    (table : TableMemory m tree f work)
    (cursors : Cursors m sp lit dst left segment stream left avail ls)
    (partition : ns.sum = left) (total : left < 2^31) (width : segment < 2^31)
    (mode : readLE m 4 (lit+8) = kind) (compressed : kind = 2 ∨ kind = 3)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (segmentAt : readLE m 4 (lit+84) = segment) (availAt : readLE m 4 (lit+88) = avail) :
    let spec := wireReadLiterals bitRead payload limit prior
    ∃ after, calls r f lit dst m ns = some (spec.isSome, after) ∧
      (∀ p, Readable sp lit dst left p → after p = m p) ∧
      ∀ output next rest, spec = some (output, next, rest) →
        next = some tree ∧ rest = tail ∧ readLE after 4 (lit+12) = 0 ∧
          Appended .empty output after dst left := by
  obtain ⟨after, run, kept, result⟩ := drive_drain .empty ns stack layout table cursors partition
    total width mode compressed streamAt leftAt segmentAt availAt
  dsimp only
  rw [loaded_wire parsed, drain_marker table.filled, Option.isSome_map]
  refine ⟨after, run, kept, ?_⟩
  intro output next rest ok
  obtain ⟨data, drained, eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  exact ⟨rfl, rfl, result _ drained⟩

end RegScript.RVCopyLiterals
