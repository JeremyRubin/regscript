import RegScript.RV.Copy.Segment

namespace RegScript.RVCopyLiterals
open RV64 Zstd

/-- A byte needed again by the current or a later stream must survive
the stack saves, writes to Literals and the whole destination span. -/
def Readable (sp lit dst n p : Nat) : Prop :=
  (p < sp ∨ sp+64 ≤ p) ∧ (p < lit ∨ lit+92 ≤ p) ∧ (p < dst ∨ dst+n ≤ p)

structure Layout (sp lit f work dst n : Nat) : Prop where
  record : lit+92 ≤ 2^64
  header : f+12 ≤ 2^64
  table : work+9216 ≤ 2^64
  room : dst+n < 2^64
  separate : dst+n ≤ lit ∨ lit+92 ≤ dst
  stack : lit+92 ≤ sp ∨ sp+64 ≤ lit
  output : dst+n ≤ sp ∨ sp+64 ≤ dst
  frameAway : dst+n ≤ f ∨ f+12 ≤ dst
  tableAway : dst+n ≤ work+5120 ∨ work+9216 ≤ dst
  frameSafe : lit+92 ≤ f ∨ f+12 ≤ lit
  tableSafe : lit+92 ≤ work+5120 ∨ work+9216 ≤ lit
  frameStack : sp+64 ≤ f ∨ f+12 ≤ sp
  tableStack : sp+64 ≤ work+5120 ∨ work+9216 ≤ sp

structure TableMemory (m : RAM) (tree : Huffman) (f work : Nat) : Prop where
  filled : Filled tree
  logAt : readLE m 4 (f+8) = tree.log
  workAt : readLE m 8 f = work
  stored : TableAt m work tree

variable {m after : RAM} {tree : Huffman} {sp lit f work dst n : Nat}

theorem Layout.rest (l : Layout sp lit f work dst n) (a : Nat) (le : a ≤ n) :
    Layout sp lit f work (dst+a) (n-a) := by
  obtain ⟨rec', h, t, room, sep, stack, out, fa, ta, fs, ts, fh, th⟩ := l
  exact ⟨rec', h, t, by omega, by omega, stack, by omega, by omega, by omega, fs, ts, fh, th⟩

theorem TableMemory.same (table : TableMemory m tree f work) (l : Layout sp lit f work dst n)
    (same : ∀ p, Readable sp lit dst n p → after p = m p) :
    TableMemory after tree f work := by
  have a := l.frameAway
  have b := l.tableAway
  have c := l.frameSafe
  have d := l.tableSafe
  have e := l.frameStack
  have g := l.tableStack
  have header (p : Nat) (lo : f ≤ p) (hi : p < f+12) : after p = m p :=
    same p (by unfold Readable; omega)
  exact ⟨table.filled,
    (read_same _ _ fun p _ _ => header p (by omega) (by omega)).trans table.logAt,
    (read_same _ _ fun p _ _ => header p (by omega) (by omega)).trans table.workAt,
    table.stored.same table.filled fun p _ _ => same p (by unfold Readable; omega)⟩

/-- The output bytes and header fields for one iteration may change.
Other streams, the frame inputs and the saved stack are preserved. -/
theorem segment_outside {stream count : Nat}
    (index : stream < 4) (len : count ≤ n)
    (kept : ∀ p, Unwritten lit stream dst count p → after p = m p) (p : Nat)
    (outside : p < dst ∨ dst+n ≤ p) (away : p < lit+12 ∨ lit+92 ≤ p) :
    after p = m p := by
  exact kept p (by unfold Unwritten Outside; omega)

end RegScript.RVCopyLiterals
