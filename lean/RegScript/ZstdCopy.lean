import RegScript.CopyTrees
import RegScript.ZstdMatch

/-! The constant-width copy in the compact Zstd decoder. The two writes
can overlap each other but must read from a disjoint source. The model
uses byte addresses and the usual effect of memcpy on backed ranges.
Both Clang trees use the production unit with fortification disabled. -/
namespace RegScript.ZstdCopy

open FourHNative (Memory history nativeSchedule copyBytes)
open ZstdMatch (copyPieces pagePieces)
open RestrictedC

set_option maxRecDepth 4096 in
theorem match_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "copy_match" ["-D_FORTIFY_SOURCE=0"] =
      copyMatch.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

set_option maxRecDepth 4096 in
theorem ends_source :
    ∃ narrow, cTree! "../p2mr-program-compression/z16.c" "copy_ends" ["-D_FORTIFY_SOURCE=0"] =
      copyEnds.tree narrow := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

private theorem width_bounds {n : Nat} (lo : copyMatch.minimum ≤ n) (hi : n ≤ copyMatch.maximum) :
    copyMatch.width n ≤ n ∧ n ≤ 2 * copyMatch.width n := by
  simp only [copyMatch, MatchProgram.width, List.foldr] at *
  repeat' first | omega | split

/-- Each individual memcpy stays in its range and uses disjoint
addresses, even if the first and second writes overlap. -/
theorem end_bounds {src dst n : Nat} (apart : src + n ≤ dst ∨ dst + n ≤ src)
    (lo : copyMatch.minimum ≤ n) (hi : n ≤ copyMatch.maximum) (offset : EndOffset) :
    let width := copyMatch.width n
    let i := offset.eval n width
    width ≤ n ∧ i + width ≤ n ∧
      (src + i + width ≤ dst + i ∨ dst + i + width ≤ src + i) := by
  have := width_bounds lo hi
  cases offset <;> simp only [EndOffset.eval] <;> omega

private def writeEnd (m : Memory) (src dst n w : Nat) (offset : EndOffset) : Memory :=
  let i := offset.eval n w
  copyBytes m (src+i) (dst+i) w

def ends (m : Memory) (src dst n w : Nat) : Memory :=
  writeEnd (writeEnd m src dst n w copyEnds.first) src dst n w copyEnds.second

/-- Either physical order works. Every byte written twice has the same
value both times. The equality also covers bytes outside the destination. -/
theorem ends_eq (m : Memory) {src dst n w : Nat}
    (apart : src + n ≤ dst ∨ dst + n ≤ src) (fits : w ≤ n) (covers : n ≤ 2 * w) :
    ends m src dst n w = copyBytes m src dst n := by
  funext i
  simp only [ends, writeEnd, copyEnds, EndOffset.eval, Nat.add_zero, copyBytes]
  split
  · rename_i second
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1
    omega
  · split
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]

/-- Reuse the overlap loop proved for the historical decoder. The
two calls' source and destination addresses come from the program.
The logical source address is pos - distance even in paged output. -/
private def call (t : Transfer) : FourHNative.CopyCall :=
  let target : FourHNative.Address := match t.target with
    | .dst => .prefix
    | .cursor => .cursor
  let source : FourHNative.Address := match t.source with
    | .src => .behind
    | .dst => .prefix
  ⟨target, source⟩

private def run (program : MatchProgram) (m : Memory) (p d n : Nat) : Memory :=
  if n ≤ d ∧ n ≤ program.maximum ∧ program.minimum ≤ n then
    ends m (p-d) p n (program.width n)
  else
    let slow : FourHNative.Schedule := ⟨call program.seed, call program.step⟩
    slow.run m p d n

def copy := run copyMatch

theorem copy_eq (m : Memory) (p d n : Nat) (positive : 0 < d) (backed : d ≤ p) :
    copy m p d n = nativeSchedule.run m p d n := by
  unfold copy run
  split
  · rename_i fast
    have ⟨fits, covers⟩ := width_bounds fast.2.2 fast.2.1
    rw [ends_eq m (by omega) fits covers, ZstdMatch.lane_step m positive fast.1]
  · rfl

theorem resident (m : Memory) {p d n : Nat} (positive : 0 < d) (backed : d ≤ p) :
    LZ4Block.copyMatch d n (history m p) = some (history (copy m p d n) (p+n)) := by
  rw [copy_eq m p d n positive backed]
  exact FourHNative.copyMatch_eq m positive backed

theorem scheduled (m : Memory) {p d n : Nat} (positive : 0 < d) (backed : d ≤ p)
    (bounded : n ≤ 16384) :
    LZ4Block.copyMatch d n (history m p) =
      some (history (copyPieces copy m p d (pagePieces p d n)) (p+n)) := by
  rw [ZstdMatch.pieces_congr copy_eq m positive backed]
  exact (ZstdMatch.scheduled_match m positive backed bounded).2

/-- The contiguous P2 path starts inside an already installed page.
After its literals every match source is in that same page, the whole
match is one piece, and only the final advance can finish the page. -/
theorem local_page {pos literals n d : Nat}
    (inside : pos % 2048 ≠ 0) (fits : pos % 2048 + literals + n ≤ 2048)
    (localRead : d ≤ pos % 2048 + literals) (positive : 0 < d) (nonempty : 0 < n) :
    (pos - 1) / 2048 = pos / 2048 ∧
    (pos + literals) / 2048 = pos / 2048 ∧
    (pos + literals - d) / 2048 = pos / 2048 ∧
    (pos + literals + n - 1) / 2048 = pos / 2048 ∧
    d ≤ pos + literals ∧ d ≤ 16384 ∧ pagePieces (pos + literals) d n = [n] := by
  have whole : ZstdMatch.pieceLength (pos + literals) d n = n := by
    unfold ZstdMatch.pieceLength
    omega
  have one : pagePieces (pos + literals) d n = [n] := by
    rw [pagePieces, dif_pos nonempty]
    simp only [whole, Nat.sub_self]
    rw [pagePieces, dif_neg (by omega)]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, one⟩

end RegScript.ZstdCopy
