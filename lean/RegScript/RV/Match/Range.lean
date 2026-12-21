import RegScript.RVDestinationMemory

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open ZstdMatch (pieceLength piece_bounds)

set_option maxRecDepth 8192

theorem in_buffer (tape : ByteArray) {size pos width : Nat}
    (present : pos+width ≤ size) (inside : pos%2048+width ≤ 2048) :
    Physical.address (pageSlot wordRead tape) pos + width ≤ min size 131072 := by
  have bound := pageSlot_bound tape (pos/2048)
  unfold Physical.address
  by_cases early : pos/2048 < 64
  · rw [pageSlot, if_pos early]
    omega
  · omega

/-- The first memcpy only reads bytes in the seed. These ranges are
disjoint even for a logical overlap, and in bounds even if the final
page occupies only part of the physical buffer. -/
theorem seed_ranges (tape : ByteArray) (base : Nat) {size pos dist len width : Nat}
    (valid : dist ≤ pos) (positive : 0 < len) (enough : pos+len ≤ size)
    (live : available (pageSlot wordRead tape) pos dist)
    (fits : width ≤ min dist (pieceLength pos dist len)) :
    let dst := RVDestination.address tape base pos
    let src := RVDestination.address tape base (pos-dist)
    let endPtr := base + min size 131072
    base ≤ dst ∧ dst + width ≤ endPtr ∧ base ≤ src ∧ src + width ≤ endPtr ∧
      (src + width ≤ dst ∨ dst + width ≤ src) := by
  let slot := pageSlot wordRead tape
  let current := fun s => (owner slot s (pos/2048+1)).getD 0
  have held : current (slot ((pos-dist)/2048)) = (pos-dist)/2048 := by
    unfold current
    rw [(available_iff_owner slot pos dist).mp live]
    rfl
  have installed : current (slot (pos/2048)) = pos/2048 := by
    simp [current, owner]
  have apart := ZstdMatch.seed_disjoint slot current valid positive held installed
  have bounds := piece_bounds (p := pos) (d := dist) positive
  have dst := in_buffer tape (size := size) (pos := pos) (width := width) (by omega) (by omega)
  have src := in_buffer tape (size := size) (pos := pos-dist) (width := width)
    (by omega) (by omega)
  simp only [RVDestination.address, Physical.address, slot, Nat.mul_comm 2048] at apart dst src ⊢
  omega

end RegScript.RVPagedMatch
