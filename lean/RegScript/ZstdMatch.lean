import RegScript.FourHNativeCopy

/-! Compact Zstd uses the same overlap semantics as 4HALF. Work here with
logical output addresses after checking the match distance and the source
page owner. Physical slot selection and the entropy decoder are separate. -/
namespace RegScript.ZstdMatch

open FourHNative (Memory history nativeSchedule copyBytes)

/-- A piece reads from the output of the preceding pieces. -/
def copyPieces (step : Memory → Nat → Nat → Nat → Memory)
    (m : Memory) (pos distance : Nat) : List Nat → Memory
  | [] => m
  | n :: ns => copyPieces step (step m pos distance n) (pos + n) distance ns

/-- Any partition of a match into seed-and-double copies gives the same
history as a single byte-at-a-time copy, including at distance one. -/
theorem pieces_eq (m : Memory) {p d : Nat} (positive : 0 < d) (backed : d ≤ p)
    (parts : List Nat) :
    LZ4Block.copyMatch d parts.sum (history m p) =
      some (history (copyPieces nativeSchedule.run m p d parts) (p + parts.sum)) := by
  induction parts generalizing p m with
  | nil => simp [LZ4Block.copyMatch, copyPieces]
  | cons n ns ih =>
    rw [List.sum_cons, LZ4Block.copyMatch_add, FourHNative.copyMatch_eq m positive backed]
    simp only [Option.bind, copyPieces, ← Nat.add_assoc]
    exact ih _ (by omega)

/-- A local fast path can replace the copy primitive across any partition.
There is no minimum piece length, even when the whole match is long. -/
theorem pieces_congr {step : Memory → Nat → Nat → Nat → Memory}
    (refines : ∀ (m : Memory) (p d n : Nat), 0 < d → d ≤ p →
      step m p d n = nativeSchedule.run m p d n)
    (m : Memory) {p d : Nat} (positive : 0 < d) (backed : d ≤ p) (parts : List Nat) :
    copyPieces step m p d parts = copyPieces nativeSchedule.run m p d parts := by
  induction parts generalizing m p with
  | nil => rfl
  | cons n ns ih =>
    rw [copyPieces, copyPieces, refines m p d n positive backed]
    exact ih _ (by omega)

/-- For a match no longer than the distance the seed copy is sufficient.
This lets a specialized short copy refine the same operation. -/
theorem lane_step (m : Memory) {p d n : Nat} (positive : 0 < d) (short : n ≤ d) :
    copyBytes m (p - d) p n = nativeSchedule.run m p d n := by
  rw [FourHNative.copy_effect _ _ _ _ positive]
  funext i
  change _ = (if p ≤ i ∧ i < p + n then m (p - d + (i - p) % d) else m i)
  unfold copyBytes
  split
  · rw [Nat.mod_eq_of_lt (show i-p < d by omega)]
  · rfl

/-- Split at the next destination or source page boundary, as in emit_paged_match. -/
def pieceLength (p d n : Nat) := min (min n (2048 - p % 2048)) (2048 - (p - d) % 2048)

theorem piece_bounds {p d n : Nat} (nonempty : 0 < n) :
    0 < pieceLength p d n ∧ pieceLength p d n ≤ n ∧
    p % 2048 + pieceLength p d n ≤ 2048 ∧
    (p - d) % 2048 + pieceLength p d n ≤ 2048 := by
  unfold pieceLength
  omega

/-- Only the seed reads the source page. A slot has one owner, so it
can alias the destination slot only for a match within the same page.
The disjoint intervals need not be in increasing physical order. -/
theorem seed_disjoint (slot owner : Nat → Nat) {p d n : Nat}
    (backed : d ≤ p) (nonempty : 0 < n)
    (source : owner (slot ((p - d) / 2048)) = (p - d) / 2048)
    (dest : owner (slot (p / 2048)) = p / 2048) :
    let src := 2048 * slot ((p - d) / 2048) + (p - d) % 2048
    let dst := 2048 * slot (p / 2048) + p % 2048
    let seed := min d (pieceLength p d n)
    src + seed ≤ dst ∨ dst + seed ≤ src := by
  have := piece_bounds (p := p) (d := d) nonempty
  dsimp only
  by_cases same : slot ((p - d) / 2048) = slot (p / 2048)
  · rw [same, dest] at source
    omega
  · omega

def pagePieces (p d n : Nat) : List Nat :=
  if _h : 0 < n then
    let k := pieceLength p d n
    k :: pagePieces (p + k) d (n - k)
  else []
termination_by n
decreasing_by
  have := (piece_bounds (p := p) (d := d) _h).1
  omega

/-- Every nonfinal piece crosses at least one page boundary. Count
the source and destination boundaries separately, even if they coincide. -/
private def pages (p d : Nat) := p / 2048 + (p - d) / 2048

private theorem page_progress {p d n : Nat} (backed : d ≤ p)
    (more : pieceLength p d n < n) :
    pages p d + 1 ≤ pages (p + pieceLength p d n) d := by
  unfold pieceLength pages at *
  omega

private theorem page_accounting {p d n : Nat} (backed : d ≤ p) :
    (pagePieces p d n).sum = n ∧
    (pagePieces p d n).length + pages p d ≤ 1 + pages (p + n) d := by
  rw [pagePieces]
  split
  · rename_i nonempty
    let k := pieceLength p d n
    have ⟨pos, bound, _⟩ := piece_bounds (p := p) (d := d) nonempty
    have sub := page_accounting (p := p+k) (d := d) (n := n-k) (by omega)
    rw [show p+k+(n-k) = p+n by omega] at sub
    simp only [List.sum_cons, List.length_cons]
    change k + (pagePieces (p+k) d (n-k)).sum = n ∧
      (pagePieces (p+k) d (n-k)).length + 1 + pages p d ≤ 1 + pages (p+n) d
    by_cases more : k < n
    · have : pages p d + 1 ≤ pages (p+k) d := page_progress backed more
      omega
    · have done : pagePieces (p+k) d (n-k) = [] := by
        rw [pagePieces, dif_neg (by omega)]
      rw [done]
      simp only [List.length_nil, List.sum_nil]
      unfold pages
      omega
  · simp [show n = 0 by omega]
termination_by n
decreasing_by omega

/-- A match fits in one 16 KiB P2 block. It touches at most nine pages
at each end and needs at most seventeen pieces, with identical output
to a single overlapping copy. -/
theorem scheduled_match (m : Memory) {p d n : Nat} (positive : 0 < d) (backed : d ≤ p)
    (bounded : n ≤ 16384) :
    (pagePieces p d n).length ≤ 17 ∧
    LZ4Block.copyMatch d n (history m p) =
      some (history (copyPieces nativeSchedule.run m p d (pagePieces p d n)) (p + n)) := by
  have ⟨total, count⟩ := page_accounting (n := n) backed
  constructor
  · unfold pages at count
    omega
  · simpa only [total] using pieces_eq m positive backed (pagePieces p d n)

end RegScript.ZstdMatch
