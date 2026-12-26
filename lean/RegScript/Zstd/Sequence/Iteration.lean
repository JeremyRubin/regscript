import RegScript.Zstd.Sequence.First
import RegScript.Zstd.Sequence.Step

/-! A successful command preserves the bounds on all three FSE indices and consumes
    bounded lengths. A zero-width transition need not decrease the
    remaining bit count. The output stage still checks the distance
    against the bytes available after copying the literal run. -/
namespace RegScript.Zstd.Sequence

structure Iteration (tables : Tables) (left literals room : Nat) (prior : Recent)
    (cmd : Command) : Prop where
  states : cmd.states.InRange tables
  left : cmd.left ≤ left
  literals : cmd.step.literals ≤ literals
  minimum : 3 ≤ cmd.step.length
  length : cmd.step.length ≤ room
  positive : 0 < cmd.step.distance
  distance : cmd.step.distance = cmd.recent.first
  history : prior.first < 2^31 → prior.second < 2^31 → prior.third < 2^31 →
    cmd.recent.first < 2^31 ∧ cmd.recent.second < 2^31 ∧ cmd.recent.third < 2^31

private theorem history_bound {v : Offset} {r : Recent} {empty : Bool} (size : v.val < 2^18)
    (one : r.first < 2^31) (two : r.second < 2^31) (three : r.third < 2^31) :
    let next := resolve v empty r
    next.first < 2^31 ∧ next.second < 2^31 ∧ next.third < 2^31 := by
  simp only [resolve,RestrictedC.OffsetProgram.eval]
  split
  · exact ⟨one,two,three⟩
  dsimp only
  refine ⟨?_,one,?_⟩
  · split
    · split
      · omega
      split <;> assumption
    omega
  split <;> assumption

open FirstRequest in
theorem iteration {input : ByteArray} {tables : Tables} {states : States}
    {left literals room remaining : Nat} {prior : Recent} {cmd : Command}
    (valid : tables.Valid) (indices : states.InRange tables)
    (ok : seqStep seqOps bitRead input tables states left literals room prior remaining = some cmd) :
    Iteration tables left literals room prior cmd := by
  have updated := Sequence.step valid indices (by rwa [wordRead_eq])
    (input := input) (left := left) (lit := literals) (room := room) (n := remaining)
    (r := prior) (cmd := cmd)
  let s : SeqStream := ⟨input,tables,states,left,remaining+1⟩
  obtain ⟨l,o,d,b,c,mb,lb,r⟩ := request (s := s) valid indices
  change seqStep seqOps bitRead s.input s.tables s.states s.left literals room prior
    (s.count-1) = some cmd at ok
  have good : ¬ Bad s o b c mb lb literals room := by
    intro bad
    rw [r.reject bad] at ok
    contradiction
  rw [r.outcome (Nat.zero_lt_succ remaining) good prior] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next nz =>
    cases ok
    unfold Bad at good
    refine ⟨updated,?_,?_,?_,?_,Nat.pos_of_ne_zero nz,rfl,?_⟩
    · change nextLeft s l o d b c ≤ s.left
      simp only [nextLeft]
      split <;> omega
    · change FirstRequest.literals s o b c lb ≤ _
      unfold FirstRequest.literals
      omega
    · exact Nat.le_trans r.minimum (Nat.le_add_right _ _)
    · change matchLength s o b mb ≤ _
      unfold matchLength
      omega
    apply history_bound (v := offsetValue s o)
    have : 2^o.symbol ≤ 2^17 := Nat.pow_le_pow_right (by decide) (by omega)
    have := bitRead_bound s.input (s.left-o.symbol) o.symbol
    unfold offsetValue
    dsimp only
    omega

end RegScript.Zstd.Sequence
