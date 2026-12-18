import RegScript.ZstdPages

/-! Byte addressing in the P2 slot array. Replay the writes of a logical
prefix over an arbitrary initial buffer. No claim about an evicted page
survives installation of its replacement. A callback observes its span
at the time of emission, before any subsequent page is installed. -/
namespace RegScript.Zstd.Physical

open FourHNative (Memory)
open ZstdMatch (pieceLength piece_bounds)

def address (slot : Nat → Nat) (i : Nat) := slot (i / 2048) * 2048 + i % 2048

theorem address_bound (tape : ByteArray) (i : Nat) :
    address (pageSlot wordRead tape) i < 131072 := by
  have := pageSlot_bound tape (i / 2048)
  unfold address
  omega

def replay (slot : Nat → Nat) (initial bytes : Memory) : Nat → Memory
  | 0 => initial
  | p+1 => fun atByte =>
      if atByte = address slot p then bytes p else replay slot initial bytes p atByte

/-- The owner includes the destination installation, even before any
byte of that page has been written. A different index in the same page
has a different offset. A later page cannot use this slot. -/
theorem read_owned (slot : Nat → Nat) (initial bytes : Memory) {i n current : Nat}
    (written : i < n) (frontier : n ≤ 2048 * (current + 1))
    (owned : owner slot (slot (i / 2048)) (current + 1) = some (i / 2048)) :
    replay slot initial bytes n (address slot i) = bytes i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [replay]
    dsimp only
    by_cases same : i = n
    · simp [same]
    · have distinct : address slot i ≠ address slot n := by
        intro alias
        unfold address at alias
        have slotEq : slot (n / 2048) = slot (i / 2048) := by omega
        have holds := (live_iff_owner slot (src := i / 2048) (current := current)
          (by omega)).mpr owned
        exact (live_iff ..).mp holds (n / 2048) (by omega) (by omega) slotEq
      rw [if_neg distinct, ih (by omega) (by omega)]

theorem address_add (slot : Nat → Nat) {p i : Nat} (within : p % 2048 + i < 2048) :
    address slot (p+i) = address slot p + i := by
  unfold address
  rw [show (p+i)/2048 = p/2048 by omega]
  omega

/-- The seed of a match is backed by the same logical bytes in the slot
array. Any overlap after the seed is handled within the destination. -/
theorem seed (slot : Nat → Nat) (initial bytes : Memory) {p d n i : Nat}
    (backed : d ≤ p) (checked : available slot p d)
    (offset : i < min d (pieceLength p d n)) :
    replay slot initial bytes p (address slot (p-d) + i) = bytes (p-d+i) := by
  have src : (p-d) % 2048 + i < 2048 := by unfold pieceLength at offset; omega
  rw [← address_add slot src]
  have h := (available_iff_owner ..).mp checked
  exact read_owned _ _ _ (current := p/2048) (by omega) (by omega)
    (by rw [show (p-d+i)/2048 = (p-d)/2048 by omega]; exact h)

def callback (slot : Nat → Nat) (initial bytes : Memory) (p n : Nat) : List UInt8 :=
  let memory := replay slot initial bytes (p * 2048 + n)
  (List.range n).map (fun i => memory (slot p * 2048 + i))

theorem callback_eq (slot : Nat → Nat) (initial bytes : Memory) (p n : Nat)
    (fits : n ≤ 2048) :
    callback slot initial bytes p n = (List.range n).map (fun i => bytes (p * 2048 + i)) := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have page : (p * 2048 + i) / 2048 = p := by omega
  have addr : address slot (p * 2048 + i) = slot p * 2048 + i := by
    rw [address, page]; omega
  rw [← addr]
  apply read_owned _ _ _ (current := p) (by omega) (by omega)
  rw [page, owner, if_pos rfl]

/-- A fragment may finish a full page or a short final page. In both
cases the callback starts at the beginning of the page and reports
all bytes through the just-completed fragment. -/
theorem advance (slot : Nat → Nat) (initial bytes : Memory) {pos n size : Nat}
    (positive : 0 < n) (fits : pos % 2048 + n ≤ 2048) (space : pos + n ≤ size)
    (visit : (pos + n) % 2048 = 0 ∨ pos + n = size) :
    let start := pos / 2048 * 2048
    let count := pos + n - start
    let memory := replay slot initial bytes (pos + n)
    count = min 2048 (size - start) ∧
    (List.range count).map (fun i => memory (slot (pos / 2048) * 2048 + i)) =
      (List.range count).map (fun i => bytes (start + i)) := by
  dsimp only
  refine ⟨by omega, ?_⟩
  have h := callback_eq slot initial bytes (pos / 2048) (pos + n - pos / 2048 * 2048) (by omega)
  unfold callback at h
  rw [Nat.add_sub_of_le (by omega)] at h
  exact h

/-- Concatenate the page snapshots in callback order. Even a slot reused
many times supplies the original page before its next installation. -/
def observed (slot : Nat → Nat) (initial bytes : Memory) (size : Nat) : List UInt8 :=
  (List.range ((size + 2047) / 2048)).flatMap fun p =>
    callback slot initial bytes p (min 2048 (size - p * 2048))

theorem observed_eq (slot : Nat → Nat) (initial bytes : Memory) (size : Nat) :
    observed slot initial bytes size = (List.range size).map bytes := by
  have snapshots (n : Nat) (bound : n ≤ (size + 2047) / 2048) :
      ((List.range n).flatMap fun p =>
        callback slot initial bytes p (min 2048 (size - p * 2048))) =
        (List.range (min size (n * 2048))).map bytes := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih (by omega),
        Nat.min_eq_right (show n * 2048 ≤ size by omega),
        show min size ((n+1) * 2048) = n * 2048 + min 2048 (size - n * 2048) by omega,
        List.range_add, List.map_append, List.map_map, List.flatMap_singleton,
        callback_eq _ _ _ _ _ (by omega)]
      rfl
  simpa [observed, Nat.min_eq_left (show size ≤ (size + 2047) / 2048 * 2048 by omega)]
    using snapshots ((size + 2047) / 2048) (Nat.le_refl _)

end RegScript.Zstd.Physical
