import RegScript.RV.Copy.Segment
import RegScript.ZstdLiterals

namespace RegScript.RVCopyLiterals
open Zstd Zstd.LiteralSource

structure Lane where
  input : ByteArray
  base : Nat
  bits : Nat
  avail : Nat

def Lane.literal (tree : Huffman) (l : Lane) : Segment :=
  ⟨.coded (prepareTable tree.runs) tree.log l.input l.bits, l.avail⟩

def Lane.drop (l : Lane) (n bits : Nat) : Lane :=
  { l with avail := l.avail-n, bits := bits }

theorem request_zero {tree : Huffman} (filled : Filled tree) (old : ByteArray)
    (rest : List Lane) (live : ∀ a ∈ rest, 0 < a.avail) :
    copy old 0 (rest.map (Lane.literal tree)) = some (old, rest.map (Lane.literal tree)) := by
  cases rest with
  | nil => rfl
  | cons a rest =>
    have more := live a (by simp)
    rw [List.map_cons, copy]
    simp [Lane.literal, LiteralSource.read, guard, filled.1, grouped_eq _ _ _ _ _ _ filled.1, scalar, more]

/-- The machine can stop at an exact segment boundary. If any lanes
remain, the model's recursive zero-byte request preserves both
the output and the remaining lanes because the next lane still
has symbols available. -/
theorem request_cons {tree : Huffman} (filled : Filled tree) (old : ByteArray)
    (pending : Nat) (l : Lane) (rest : List Lane) (live : ∀ a ∈ rest, 0 < a.avail) :
    copy old pending ((l::rest).map (Lane.literal tree)) =
      (segmentRead tree l.input l.bits old pending l.avail).bind fun mid =>
        if pending = min pending l.avail then
          some (mid.2, (if l.avail-pending = 0 then rest
            else l.drop pending mid.1 :: rest).map (Lane.literal tree))
        else copy mid.2 (pending-min pending l.avail) (rest.map (Lane.literal tree)) := by
  rw [List.map_cons, copy]
  simp only [Lane.literal, LiteralSource.read, guard, if_pos filled.1, pure, bind, Option.bind_some, segmentRead]
  cases grouped (prepareTable tree.runs) tree.log l.input l.bits old (min pending l.avail) with
  | none => rfl
  | some pair =>
    obtain ⟨bits, output⟩ := pair
    by_cases short : pending < l.avail
    · simp [Nat.min_eq_left (Nat.le_of_lt short), short, Nat.ne_of_gt (Nat.sub_pos_of_lt short),
        Lane.literal, Lane.drop]
    · have enough : l.avail ≤ pending := by omega
      simp only [Nat.min_eq_right enough, Nat.lt_irrefl, if_false, Nat.sub_self, finished,
        beq_iff_eq, ne_eq, not_true_eq_false, false_or, Option.bind_some]
      by_cases done : bits = 0
      · by_cases exactSize : pending = l.avail
        · subst pending
          simpa [done] using request_zero filled output rest live
        · simp [done, exactSize]
      · simp [done]

private theorem scalar_le {lookup log input left old n remaining output}
    (ok : scalar lookup log input left old n = some (remaining, output)) :
    remaining ≤ left := by
  induction n generalizing left old with
  | zero => simp [scalar] at ok; exact Nat.le_of_eq ok.1.symm
  | succ n ih =>
    simp only [scalar, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨c, _, step⟩ := ok
    split at step <;> try contradiction
    exact Nat.le_trans (ih step) (Nat.sub_le _ _)

theorem segmentRead_le {tree : Huffman} {input old : ByteArray}
    {bits pending avail : Nat} {mid : Nat × ByteArray}
    (filled : Filled tree) (ok : segmentRead tree input bits old pending avail = some mid) :
    mid.1 ≤ bits := by
  rw [segmentRead, grouped_eq _ _ _ _ _ _ filled.1] at ok
  split at ok
  · contradiction
  · rename_i remaining output decoded
    split at ok <;> try contradiction
    rw [← Option.some.inj ok]
    exact scalar_le decoded

end RegScript.RVCopyLiterals
