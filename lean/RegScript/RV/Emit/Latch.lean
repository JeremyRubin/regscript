import RegScript.RV.Emit.Body
import RegScript.RV.Emit.Next

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (move)

set_option maxRecDepth 16384

private theorem latch (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+4) 245 s =
      let pending := m.subWord (s 8) (s 15)
      let t := put (put (put s 8 pending) 20 (m.plus 0 1)) 17 (m.plus (s 5) 0)
      if pending = 0 then execute m code k 360 t else execute m code k 249 t := by rfl

variable {r s t : Registers} {sp lit dst pending count avail : Nat}

theorem Frame.stream (frame : Frame r sp s)
    (same : ∀ i, i ∉ [5,16,17] → t i = s i) : Frame r sp t := by
  refine ⟨(same 2 (by decide)).trans frame.sp, ?_⟩
  intro i hi
  exact (same i (by simp; unfold fixed at hi; omega)).trans (frame.same i hi)

theorem drive_latch (k : Nat) (ready : Ready r s sp lit dst pending 0)
    (size : s 15 = count) (le : count ≤ pending) (small : pending < 2^31)
    (left : t 5 = avail) (bound : avail < 2^31)
    (same : ∀ i, i ∉ [5,16,17] → t i = s i) :
    ∃ u, execute rv code (k+4) 245 t =
        execute rv code k (if pending = count then 360 else 249) u ∧
      Ready r u sp lit dst (pending-count) avail := by
  have sub : rv.subWord (t 8) (t 15) = pending-count := by
    rw [same 8 (by decide), ready.count, same 15 (by decide), size]
    change subw pending count = _
    rw [subw, sx, if_pos (by omega)]
    omega
  refine ⟨put (put (put t 8 (pending-count)) 20 1) 17 avail, ?_, ?_, rfl,
    (same 9 (by decide)).trans ready.ptr, (same 18 (by decide)).trans ready.header,
    (same 10 (by decide)).trans ready.out, (same 11 (by decide)).trans ready.small,
    (same 12 (by decide)).trans ready.bits, (same 13 (by decide)).trans ready.offset,
    (same 14 (by decide)).trans ready.width, rfl, fun _ => rfl⟩
  · rw [latch, sub, left, move (by omega)]
    dsimp only
    by_cases done : pending = count
    · rw [if_pos (by omega : pending-count = 0), if_pos done]
      rfl
    · rw [if_neg (by omega : pending-count ≠ 0), if_neg done]
      rfl
  · exact (((ready.frame.stream same).write (by decide)).write (by decide)).write (by decide)

theorem reject (k : Nat) (frame : Frame r sp s) :
    ∃ t, execute rv code (k+2) 347 s = execute rv code k 360 t ∧ Frame r sp t ∧ t 20 = 0 := by
  refine ⟨put s 20 (rv.plus 0 0), ?_, frame.write (by decide), rfl⟩
  rfl

end RegScript.RVEmitLiterals
