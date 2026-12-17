import RegScript.ZstdWord
import RegScript.ZstdCopy

/-! A match on an extensible byte array, its bytewise specification and
the two native copy schedules. History is only read after checking that
the distance is positive, backed, and (for P2) still available. -/
namespace RegScript.Zstd

open FourHNative (Memory history)
open ZstdMatch (pagePieces pieceLength piece_bounds copyPieces)

def pageSlot (read : ReadBits) (tape : ByteArray) (page : Nat) :=
  if page < 64 then page else read tape ((page - 64) * 6) 6

theorem pageSlot_bound (tape : ByteArray) (page : Nat) :
    pageSlot wordRead tape page < 64 := by
  unfold pageSlot
  split
  · assumption
  · rw [wordRead_eq]
    exact bitRead_bound ..

/-- Check through the *current* page inclusively. Its installation can
evict the source even on the very first byte. At a distance of at most
16 KiB this looks back at most eight page arrivals. -/
def live (slot : Nat → Nat) (src current : Nat) :=
  (List.range (current - src)).all fun j => slot (src + 1 + j) != slot src

theorem live_iff (slot : Nat → Nat) (src current : Nat) :
    live slot src current ↔ ∀ i, src < i → i ≤ current → slot i ≠ slot src := by
  simp only [live, List.all_eq_true, List.mem_range, bne_iff_ne]
  constructor
  · intro h i lo hi
    simpa only [show src + 1 + (i - src - 1) = i by omega] using h (i - src - 1) (by omega)
  · intro h j hj
    exact h _ (by omega) (by omega)

def available (slot : Nat → Nat) (p d : Nat) :=
  live slot ((p - d) / 2048) (p / 2048)

def checkPieces (slot : Nat → Nat) (p d : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => available slot p d && checkPieces slot (p + k) d ks

def checkBytes (slot : Nat → Nat) (p d n : Nat) : Bool :=
  (List.range n).all fun j => available slot (p + j) d

/-- The owner cannot change inside a piece. Checking at its start
is equivalent to checking every byte, including for overlap. -/
theorem checkPieces_eq (slot : Nat → Nat) (p d n : Nat) (backed : d ≤ p) :
    checkPieces slot p d (pagePieces p d n) = checkBytes slot p d n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hn : 0 < n
    · have ⟨pos, fits, dst, src⟩ := piece_bounds (p := p) (d := d) hn
      let k := pieceLength p d n
      rw [pagePieces, dif_pos hn]
      dsimp only
      rw [checkPieces, ih (n-k) (by unfold k; omega) (p+k) (by omega)]
      apply Bool.eq_iff_iff.mpr
      simp only [checkBytes, Bool.and_eq_true, List.all_eq_true, List.mem_range]
      constructor
      · rintro ⟨head, rest⟩ j hj
        by_cases first : j < k
        · unfold k at first
          unfold available
          rw [show (p + j - d) / 2048 = (p - d) / 2048 by omega,
              show (p + j) / 2048 = p / 2048 by omega]
          exact head
        · have step := rest (j - k) (by unfold k at *; omega)
          rw [show p + pieceLength p d n + (j-k) = p + j by unfold k at *; omega] at step
          exact step
      · intro all
        refine ⟨by simpa using all 0 hn, ?_⟩
        intro j hj
        rw [Nat.add_assoc]
        apply all
        omega
    · rw [show n = 0 by omega, pagePieces, dif_neg (by omega)]
      rfl

abbrev Bytes := Array UInt8

def copyArray (out : Bytes) (d : Nat) : Nat → Bytes
  | 0 => out
  | n+1 => copyArray (out.push (out[out.size - d]?.getD 0)) d n

theorem copyArray_size (out : Bytes) (d n : Nat) :
    (copyArray out d n).size = out.size + n := by
  induction n generalizing out with
  | zero => simp [copyArray]
  | succ n ih => rw [copyArray, ih, Array.size_push]; omega

theorem copyArray_eq (out : Bytes) {d : Nat} (n : Nat) (positive : 0 < d) (backed : d ≤ out.size) :
    LZ4Block.copyMatch d n out.toList.reverse = some (copyArray out d n).toList.reverse := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih =>
    have h : d-1 < out.toList.length := by simp; omega
    rw [LZ4Block.copyMatch, List.getElem?_reverse h, Array.length_toList, Array.getElem?_toList,
      show out.size - 1 - (d - 1) = out.size - d by omega, copyArray,
      Array.getElem?_eq_getElem (show out.size - d < out.size by omega)]
    simpa [Array.toList_push] using
      ih (out.push out[out.size-d]) (by rw [Array.size_push]; omega)

private def memory (out : Bytes) : Memory := fun i => out[i]?.getD 0

private theorem memory_eq (out : Bytes) : history (memory out) out.size = out.toList.reverse := by
  suffices h : ∀ n ≤ out.size, history (memory out) n = (out.toList.take n).reverse by
    rw [h out.size (by omega), List.take_of_length_le (by simp)]
  intro n
  induction n with
  | zero => simp [history]
  | succ n ih =>
    intro fits
    rw [history, ih (by omega), List.take_succ_eq_append_getElem (by simp; omega)]
    simp [memory, Array.getElem?_eq_getElem (show n < out.size by omega)]

abbrev Placement := Option (Nat → Nat)
abbrev Copier := Placement → Bytes → Nat → Nat → Option Bytes

private def guarded (pages : Placement) (out : Bytes) (d n : Nat) : Prop :=
  0 < d ∧ d ≤ out.size ∧ (pages.isSome → d ≤ 16384 ∧ n ≤ 16384)

private instance (p o d n) : Decidable (guarded p o d n) := by unfold guarded; infer_instance

/-- A source check at every byte and a single-byte overlapping copy. -/
def wireCopy : Copier := fun pages out d n => do
  guard (guarded pages out d n)
  if let some slot := pages then guard (checkBytes slot out.size d n)
  let bytes ← LZ4Block.copyMatch d n out.toList.reverse
  return bytes.reverse.toArray

/-- The executable model checks each page fragment once. -/
def arrayCopy : Copier := fun pages out d n => do
  guard (guarded pages out d n)
  if let some slot := pages then guard (checkPieces slot out.size d (pagePieces out.size d n))
  return copyArray out d n

/-- The source-linked copy schedules use logical byte addresses. -/
def bulkCopy : Copier := fun pages out d n => do
  guard (guarded pages out d n)
  let p := out.size
  let m := memory out
  let final ← match pages with
    | none => pure (ZstdCopy.copy m p d n)
    | some slot => do
      let pieces := pagePieces p d n
      guard (checkPieces slot p d pieces)
      pure (copyPieces ZstdCopy.copy m p d pieces)
  return (history final (p+n)).reverse.toArray

theorem arrayCopy_eq : arrayCopy = wireCopy := by
  funext pages out d n
  by_cases h : guarded pages out d n
  · cases pages <;>
      simp [arrayCopy, wireCopy, guard, h, copyArray_eq out n h.1 h.2.1, checkPieces_eq _ _ _ _ h.2.1]
  · simp [arrayCopy, wireCopy, guard, h]; rfl

theorem bulkCopy_eq : bulkCopy = wireCopy := by
  funext pages out d n
  by_cases h : guarded pages out d n
  · cases pages with
    | none =>
      have step := ZstdCopy.resident (memory out) (n := n) h.1 h.2.1
      rw [memory_eq] at step
      simp [bulkCopy, wireCopy, guard, h, step]
    | some slot =>
      have step := ZstdCopy.scheduled (memory out) h.1 h.2.1 (h.2.2 rfl).2
      rw [memory_eq] at step
      cases ok : checkBytes slot out.size d n <;>
        simp [bulkCopy, wireCopy, guard, h, step, checkPieces_eq _ _ _ _ h.2.1, ok]
  · simp [bulkCopy, wireCopy, guard, h]; rfl

theorem arrayCopy_size {pages out d n result} (ok : arrayCopy pages out d n = some result) :
    result.size = out.size + n := by
  cases pages <;> simp [arrayCopy, guard, Option.bind_eq_some_iff] at ok <;>
    grind [copyArray_size]

end RegScript.Zstd
