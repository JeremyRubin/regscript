import RegScript.RV.Emit.Piece
import RegScript.RV.Emit.Loop

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd

/-- From the paged loop header through destination installation, including
the owner-table update on the first byte of a page. The exit is the actual
literal-mode dispatch at word 76 with the remaining instruction budget. -/
theorem drive_piece {r s : Registers} {mem : RAM}
    {f out lit remaining base start pos : Nat} {body physical h}
    (k : Nat) (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (init : RVDestination.Initial mem (schedule h) out base start pos)
    (loop : Loop r f out lit remaining s) (small : remaining < 2^31) :
    let after := applyStores (RVDestination.events (schedule h) out base start pos) mem
    ∃ j t, k ≤ j ∧
      (execute rv code (k+33) 41 s).drive mem = (execute rv code j 76 t).drive after ∧
      Loop r f out lit remaining t ∧ t 10 = pos%2048 ∧
      t 11 = base + pageSlot wordRead (schedule h) (pos/2048)*2048 ∧
      t 20 = min remaining (2048-pos%2048) ∧
      RVDestination.post mem after (schedule h) out base pos := by
  have page : pos/2048*Native.page < h.size := by unfold Native.page; omega
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  obtain ⟨reads, post⟩ := RVDestination.memory init
    (Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1)
    (RVDestination.address_bound present room) (by rw [size]; exact read_bounds ok page)
  obtain ⟨j, t, fuel, run, same, low, ptr, count⟩ := piece (k := k) ok present record room
    backing loop.output loop.threshold loop.page loop.count small reads
  refine ⟨j, t, fuel, run, loop.keep ?_, low, ptr, count, post⟩
  intro i _ stable ne
  simp [volatile] at stable
  exact same i (by omega) ne

end RegScript.RVEmitLiterals
