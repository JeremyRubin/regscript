import RegScript.CSourceFrontend
import RegScript.ZstdMatch

/-! The constant-width copy in the compact Zstd prototype. The two writes
can overlap each other but must read from a disjoint source. The model
uses byte addresses and the usual effect of memcpy on backed ranges.
Clang prints the two helpers with libc fortification macros disabled. -/
namespace RegScript.ZstdCopy

open FourHNative (Memory history nativeSchedule copyBytes)
open ZstdMatch (copyPieces pagePieces)

local elab "zstdC!" name:str : term => do
  let body ← CSource.clangDefinition name.getString (← Lean.getFileName)
    "../p2mr-program-compression/z16.c" #["-D_FORTIFY_SOURCE=0"]
  return Lean.toExpr (body.splitOn "\n")

-- Both the C rendering and the interpreter use these same thresholds.
private def tiers := [32, 16, 8, 4]
private def fallback := 2
private def maximum := 64

private def width (n : Nat) : Nat :=
  tiers.foldr (fun w next => if w ≤ n then w else next) fallback

private def copyCall (w : Nat) :=
  "            copy_ends(dst, src, n, " ++ toString w ++ ");"

private def branches (first : Bool) : List Nat → List String
  | [] => ["        else", copyCall fallback]
  | w :: ws =>
    let kw := if first then "if" else "else if"
    ("        " ++ kw ++ " (n >= " ++ toString w ++ ")") :: copyCall w :: branches false ws

private def matchC : List String :=
  ["static inline void copy_match(uint8_t *dst, const uint8_t *src, unsigned int distance, unsigned int n) __attribute__((always_inline)) {",
   "    if (n <= distance && n <= " ++ toString maximum ++ " && n >= " ++ toString fallback ++ ") {"] ++
  branches true tiers ++
  ["        return;",
   "    }",
   "    unsigned int done = smaller(distance, n);",
   "    memcpy(dst, src, done);",
   "    while (done < n)",
   "        {",
   "            unsigned int chunk = smaller(done, n - done);",
   "            memcpy(dst + done, dst, chunk);",
   "            done += chunk;",
   "        }",
   "}"]

theorem match_source : zstdC! "copy_match" = matchC := rfl

theorem ends_source : zstdC! "copy_ends" =
    ["static inline void copy_ends(uint8_t *dst, const uint8_t *src, unsigned int n, unsigned int width) __attribute__((always_inline)) {",
     "    memcpy(dst, src, width);",
     "    memcpy(dst + (n - width), src + (n - width), width);",
     "}"] := rfl

private theorem width_bounds {n : Nat} (lo : fallback ≤ n) (hi : n ≤ maximum) :
    width n ≤ n ∧ n ≤ 2 * width n := by
  simp only [fallback, maximum, width, tiers, List.foldr] at *
  repeat' first | omega | split

/-- The second write covers the last w bytes of the same range. -/
def ends (m : Memory) (src dst n w : Nat) : Memory :=
  copyBytes (copyBytes m src dst w) (src + (n-w)) (dst + (n-w)) w

/-- Either physical order works. Every byte written twice has the same
value both times. The equality also covers bytes outside the destination. -/
theorem ends_eq (m : Memory) {src dst n w : Nat}
    (apart : src + n ≤ dst ∨ dst + n ≤ src) (fits : w ≤ n) (covers : n ≤ 2 * w) :
    ends m src dst n w = copyBytes m src dst n := by
  funext i
  unfold ends copyBytes
  split
  · rename_i second
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1
    omega
  · split
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega)]

/-- Interpret the dispatch at logical byte addresses. For the slow branch
we reuse the seed-and-double semantics of the 4HALF decoder. -/
def copy (m : Memory) (p d n : Nat) : Memory :=
  if n ≤ d ∧ n ≤ maximum ∧ fallback ≤ n then ends m (p-d) p n (width n)
  else nativeSchedule.run m p d n

theorem copy_eq (m : Memory) (p d n : Nat) (positive : 0 < d) (backed : d ≤ p) :
    copy m p d n = nativeSchedule.run m p d n := by
  unfold copy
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
