import Libc.Code
import Link.Effects

/-! The byte loop preserves the original destination and writes the low
eight bits of the fill value. Only the final increment may wrap. -/
namespace RegScript.RV64.SailProof.Libc

noncomputable section

open Link

namespace Fill

private theorem advance (m : RAM) (dst byte n : Nat) (fits : dst+n+1 ≤ 2^64) :
    fillBytes (storeLE m 1 dst (rv.byte byte)) (rv.plus dst 1) byte n =
      fillBytes m dst byte (n+1) := by
  funext p
  have more : (rv.plus dst 1 ≤ p ∧ p < rv.plus dst 1 + n) ↔
      (dst < p ∧ p < dst+(n+1)) := by
    change ((dst+1) % 2^64 ≤ p ∧ p < (dst+1) % 2^64 + n) ↔ _
    by_cases zero : n = 0
    · subst n; simp; omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [fillBytes, more, storeLE]
  by_cases atByte : p = dst
  · subst p
    simp [rv]
    exact UInt8.toNat_inj.mp (by simp)
  simp only [if_neg atByte, show dst < p ↔ dst ≤ p by omega]

private def inc (w : Registers) :=
  put (put w 5 (rv.plus (w 5) 1)) 12 (rv.plus (w 12) (2^64-1))

variable {w : Registers} {m : RAM} {domain : Nat → Prop} {n pc : Nat}

private theorem branch (left : w 12 = n) :
    Path domain 49183 w m (if n = 0 then 49184 else 49180) w m := by
  apply Path.segment (fuel := 1) (by decide)
  have code : run 1 49183 w =
      if w 12 ≠ 0 then .tail (address 49180) w else .tail (address 49184) w := rfl
  rw [code, left, ite_not]
  split <;> exact Reaches.tail _ _ _ _

private theorem write (valid : w 5 < 2^64) :
    Path domain 49180 w m 49183 (inc w) (storeLE m 1 (w 5) (rv.byte (w 11))) := by
  apply Path.segment (fuel := 3) (by decide)
  have code : run 3 49180 w = .write 1 (rv.plus (w 5) 0) (rv.byte (w 11))
      (.tail (address 49183) (inc w)) := rfl
  rw [code, show rv.plus (w 5) 0 = w 5 from Nat.mod_eq_of_lt valid]
  exact Reaches.store rfl (Reaches.tail _ _ _ _)

private theorem decrement (count : w 12 = n+1) (small : w 12 < 2^64) : inc w 12 = n := by
  rw [show inc w 12 = rv.plus (w 12) (2^64-1) by simp [inc, put]]
  change (w 12 + (2^64-1)) % 2^64 = n
  omega

/-- The count determines whether the next instruction is the byte
store or the final return. The cursor only needs to be valid for stores. -/
private theorem loop (count : w 12 = n) (small : w 12 < 2^64) (room : w 5 + n ≤ 2^64)
    (link : w 1 = address pc) (fits : w 1 < 2^64) :
    ∃ t, Path domain (if n = 0 then 49184 else 49180) w m pc t (fillBytes m (w 5) (w 11) n) ∧
      Preserved w t ∧ t 10 = w 10 := by
  induction n generalizing w m with
  | zero =>
    have unchanged : fillBytes m (w 5) (w 11) 0 = m := by
      funext p
      rw [fillBytes, if_neg (by omega)]
    rw [unchanged, if_pos rfl]
    exact ⟨w, .ret rfl link fits, .refl _, rfl⟩
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero _)]
    have remaining := decrement count small
    have head := (write (w := w) (domain := domain) (m := m) (by omega)).trans (branch remaining)
    have room' : inc w 5 + n ≤ 2^64 := by
      change (w 5 + 1) % 2^64 + n ≤ 2^64
      have := Nat.mod_le (w 5 + 1) (2^64)
      omega
    obtain ⟨t, tail, keep, dst⟩ :=
      ih (m := storeLE m 1 (w 5) (rv.byte (w 11))) remaining (by omega) room' link fits
    have same : Preserved w (inc w) :=
      (Preserved.put_reg w 5 _ rfl).trans (.put_reg _ 12 _ rfl)
    rw [← advance m (w 5) (w 11) n (by omega)]
    exact ⟨t, head.trans tail, same.trans keep, dst⟩

end Fill

theorem fill {domain w m pc} (call : Link.FillCall domain w pc) (fits : w 1 < 2^64)
    (count : w 12 < 2^64) (dst : w 10 < 2^64) :
    ∃ t, Path domain 49153 w m pc t (Link.fillBytes m (w 10) (w 11) (w 12)) ∧
      Restores w t ∧ t 10 = w 10 := by
  let v := put w 5 (w 10)
  have entry : Path domain 49153 w m (if w 12 = 0 then 49184 else 49180) v m := by
    apply Path.segment (fuel := 3) (by decide)
    have code : run 3 49153 w =
        if w 12 = 0 then .tail (address 49184) (put w 5 (rv.plus (w 10) 0))
        else .tail (address 49180) (put w 5 (rv.plus (w 10) 0)) := rfl
    rw [code, show rv.plus (w 10) 0 = w 10 from Nat.mod_eq_of_lt dst]
    split <;> exact Reaches.tail _ _ _ _
  obtain ⟨t, path, keep, result⟩ := Fill.loop (w := v) (m := m) (domain := domain)
    (n := w 12) rfl count call.fits call.link fits
  have held := (Preserved.put_reg w 5 (w 10) rfl).trans keep
  exact ⟨t, entry.trans path, fun i _ quiet => held i quiet, result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
