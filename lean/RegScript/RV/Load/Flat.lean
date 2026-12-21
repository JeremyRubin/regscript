import RegScript.RV.Load.Payload
import RegScript.RV.Load.Layout

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def flatMemory (r : Registers) (m : RAM) (f src left kind width count : Nat) :=
  let initial := initialMemory r m f kind
  let counted := storeLE (consume initial (r 11) src left width) 4 (r 13+12) count
  if count ≤ r 12 then payload counted (r 11) (r 13) (src+width) (left-width)
    (if kind = 0 then count else 1)
  else counted

private theorem saved_flat {r : Registers} {m : RAM} {f src left : Nat}
    (layout : Layout r f src left) (kind width count : Nat)
    (p : Nat) (lo : f ≤ p) (hi : p < f+640) :
    flatMemory r m f src left kind width count p = applyStores (Spill.saves r f spills) m p := by
  have := layout.stable
  have := layout.apart
  unfold flatMemory payload consume initialMemory
  repeat' split
  all_goals repeat' rw [store_outside _ _ _ _ _ (by omega)]

theorem flat_bounds (byte : Nat) :
    let width := zstdLiteralProgram.rawBytes (byte/4%4)
    1 ≤ width ∧ width ≤ 3 := by
  have all : ∀ i : Fin 4, 1 ≤ zstdLiteralProgram.rawBytes i ∧
      zstdLiteralProgram.rawBytes i ≤ 3 := by decide +kernel
  exact all ⟨_, Nat.mod_lt _ (by decide : 0 < 4)⟩

/-- Raw and repeated literal sections with a complete header, including
output limit failures and missing payload bytes. -/
theorem drive_flat {r : Registers} {m : RAM} {f src left : Nat} (k : Nat)
    (layout : Layout r f src left)
    (length : readLE m 8 (r 11+8) = left) (pointer : readLE m 8 (r 11) = src) :
    let byte := (m src).toNat
    let kind := byte%4
    let width := zstdLiteralProgram.rawBytes (byte/4%4)
    let count := flatCount m src width
    let n := if kind = 0 then count else 1
    let run := (linked readLiteralsBytes (k+71) r).drive m
    kind ≤ 1 → width ≤ left →
      Returned r (if count ≤ r 12 ∧ n ≤ left-width then 1 else 0) run.1 ∧
      run.2 = flatMemory r m f src left kind width count := by
  intro byte kind width count n run raw enough
  have bounds : 1 ≤ width ∧ width ≤ 3 := flat_bounds byte
  have backed := layout.backed
  have space := layout.lit
  have away := layout.source
  have separate := layout.sourceLit
  have endPtr := layout.endPtr
  obtain ⟨j, t, budget, start, size, sp, reader, limit, record, mode, source, remaining, _, _, keep⟩ :=
    drive_checked_header (k+43) layout.room layout.stack layout.record (by omega)
      length (by omega) pointer layout.stable (by omega)
  have simple : ¬1 < kind := by omega
  rw [if_neg simple, if_neg simple] at size
  rw [if_neg simple, if_neg (Nat.not_lt.mpr enough), if_neg simple] at start
  let initial := initialMemory r m f kind
  have first : flatCount initial src width = count := by
    unfold count flatCount initial
    rw [layout.header kind enough]
  obtain ⟨l, u, spare, header, ptr, avail, total, same⟩ :=
    drive_count (width := width) (m := initial) (j-18) source remaining size reader record
      layout.record space bounds enough endPtr (by omega) (by omega)
  rw [show j-18+18 = j by omega, first] at header
  rw [first] at total
  have unchanged (i : Nat) (h : i = 2 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 15 ∨ fixed i) :
      u i = t i := by
    unfold fixed at h
    exact same _ (by omega) (by omega) (by omega) (by omega) (by omega)
  let counted := storeLE (consume initial (r 11) src left width) 4 (r 13+12) count
  obtain ⟨a, v, time, step, result, stack, stable⟩ :=
    drive_payload (l-11) counted ptr ((unchanged 11 (by simp)).trans reader)
      ((unchanged 12 (by simp)).trans limit) ((unchanged 13 (by simp)).trans record)
      avail ((unchanged 15 (by simp)).trans mode) total (by omega) (by omega) layout.record space
  rw [show l-11+11 = l by omega] at step
  have exit := drive_return (s := v) (m := m) (a-14) layout.room layout.stack
    (stack.trans ((unchanged 2 (by simp)).trans sp)) layout.ret layout.fits
    (fun i h => (stable i h).trans ((unchanged i (by simp [h])).trans (keep i h)))
    (saved_flat layout kind width count)
  rw [show a-14+14 = a by omega, result] at exit
  unfold run
  rw [start, ← initialMemory, header, step]
  exact exit

end RegScript.RVReadLiterals
