import RegScript.ZstdLiterals
import RegScript.ZstdNativeOutput

namespace RegScript.RVEmitLiterals
open Zstd Zstd.LiteralSource

private theorem scalar_prefix (prior : ByteArray) (lookup : Nat → Option Code) (log : Nat)
    (input : ByteArray) (left : Nat) (old : ByteArray) (n : Nat) :
    scalar lookup log input left (prior ++ old) n =
      (scalar lookup log input left old n).map fun p => (p.1, prior ++ p.2) := by
  induction n generalizing left old with
  | zero => rfl
  | succ n ih =>
    have push (v : UInt8) : (prior ++ old).push v = prior ++ old.push v := by
      apply ByteArray.ext
      simp
    rw [scalar, scalar]
    simp only [bind, Option.map_bind]
    apply congrArg
    funext c
    simp only [Function.comp_apply, push, ih]
    split <;> rfl

private theorem read_prefix (prior : ByteArray) (s : Source) (old : ByteArray) (n : Nat) :
    LiteralSource.read s (prior ++ old) n =
      (LiteralSource.read s old n).map fun p => (p.1, prior ++ p.2) := by
  cases s with
  | plain _ _ | repeated _ => simp [LiteralSource.read, ByteArray.append_assoc]
  | coded lookup log input left =>
    by_cases small : log ≤ 11
    · simp only [LiteralSource.read, guard, if_pos small, bind, pure, Option.bind_some,
        grouped_eq _ _ _ _ _ _ small, scalar_prefix]
      cases scalar lookup log input left old n <;> rfl
    · simp [LiteralSource.read, guard, small, failure]

private theorem drain_prefix (prior old : ByteArray) (ss : List Segment) :
    drain (prior ++ old) ss = (drain old ss).map (prior ++ ·) := by
  induction ss generalizing old with
  | nil => rfl
  | cons s ss ih =>
    rw [drain, drain, read_prefix]
    cases LiteralSource.read s.source old s.available with
    | none => rfl
    | some pair =>
      obtain ⟨cursor, data⟩ := pair
      by_cases done : finished cursor
      · simp [guard, done, ih]
      · simp [guard, done, failure]

theorem drain_from_empty (old : ByteArray) (ss : List Segment) :
    drain old ss = (drain .empty ss).map (old ++ ·) := by
  simpa using drain_prefix old .empty ss

variable {old out lit : ByteArray} {n : Nat} {ss rest : List Segment}

/-- Any request within a successfully drained literal section succeeds,
independently of the bytes already emitted by earlier sequences. -/
theorem copy_of_drain (old : ByteArray) (drained : drain .empty ss = some lit)
    (fits : n ≤ remaining ss) :
    ∃ out rest, copy old n ss = some (out, rest) := by
  have complete := copy_drain old n ss fits
  rw [drain_from_empty old, drained] at complete
  cases ok : copy old n ss with
  | none => rw [ok] at complete; contradiction
  | some pair => exact ⟨pair.1, pair.2, rfl⟩

/-- A literal request takes exactly the prefix used by the paged emitter.
The remaining cursors still decode to the suffix of the same section. -/
theorem copy_extract (drained : drain .empty ss = some lit)
    (ok : copy old n ss = some (out, rest)) (size : out.size = old.size+n) :
    out.data = Native.emit old.data lit.data 0 n ∧
      drain .empty rest = some (lit.extract n lit.size) := by
  have complete := copy_drain old n ss (by have := copy_remaining ok; omega)
  rw [ok, drain_from_empty old, drained] at complete
  change drain out rest = some (old ++ lit) at complete
  rw [drain_from_empty] at complete
  obtain ⟨more, suffix, joined⟩ := Option.map_eq_some_iff.mp complete
  have total := congrArg ByteArray.size joined
  simp only [ByteArray.size_append] at total
  have fits : n ≤ lit.size := by omega
  have split := ByteArray.extract_eq_extract_append_extract (a := lit) n (Nat.zero_le _) fits
  rw [ByteArray.extract_zero_size] at split
  rw [split, ← ByteArray.append_assoc] at joined
  have front := ByteArray.append_inj_left joined (by
    rw [ByteArray.size_append, ByteArray.size_extract]
    omega)
  rw [front, ByteArray.append_right_inj] at joined
  rw [front, Native.emit_eq, Nat.zero_add, ByteArray.data_append, ByteArray.data_extract,
    suffix, joined]
  exact ⟨rfl, rfl⟩

end RegScript.RVEmitLiterals
