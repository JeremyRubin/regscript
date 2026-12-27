import Libc.Code
import Link.Effects

/-! Both copy entries preserve the original destination in a0. The direction
  of traversal ensures that a store never clobbers a source still to be read.
  The argument does not require disjoint ranges, even for the memcpy entry. -/
namespace RegScript.RV64.SailProof.Libc

noncomputable section

open Link

namespace Move

variable {domain : Nat → Prop} {w t : Registers} {pc d s lo hi i n : Nat} {m : RAM}

/-- Exactly the destination indices in [lo,hi) have been copied.
  In particular the right-hand side always uses the entry memory. -/
def copied (m : RAM) (d s lo hi : Nat) : RAM :=
  fun p => if d+lo ≤ p ∧ p < d+hi then m (s+(p-d)) else m p

theorem empty (m : RAM) (d s i : Nat) : copied m d s i i = m := by
  funext p
  rw [copied, if_neg (by omega)]

theorem full (m : RAM) (d s n : Nat) : copied m d s 0 n = moveBytes m d s n := rfl

theorem source (outside : s + i < d+lo ∨ d+hi ≤ s + i) :
    readLE (copied m d s lo hi) 1 (s + i) = (m (s + i)).toNat := by
  simp [readLE, copied, if_neg (show ¬ (d+lo ≤ s + i ∧ s + i < d+hi) by omega)]

theorem store {l h : Nat} (range : lo ≤ hi)
    (next : (i = hi ∧ l = lo ∧ h = hi+1) ∨ (i+1 = lo ∧ l = i ∧ h = hi)) :
    storeLE (copied m d s lo hi) 1 (d + i) (m (s + i)).toNat = copied m d s l h := by
  funext p
  by_cases atByte : p = d + i
  · subst p
    simp [storeLE, copied, show d+l ≤ d + i ∧ d + i < d+h by omega]
  simp only [storeLE, if_neg atByte, copied, show (d+l ≤ p ∧ p < d+h) ↔
    (d+lo ≤ p ∧ p < d+hi) by omega]

/-- Only t0, t1 and t2 are used by these loops. -/
structure Frame (w t : Registers) : Prop where
  kept : Preserved w t
  dst : t 10 = w 10
  src : t 11 = w 11
  len : t 12 = w 12

theorem Frame.start (w : Registers) : Frame w w := ⟨.refl _, rfl, rfl, rfl⟩

theorem Frame.update (frame : Frame w t) (j x : Nat) (temp : 5 ≤ j ∧ j ≤ 7) :
    Frame w (put t j x) := by
  have vol : volatile j = true := by simp [volatile, temp]
  exact ⟨frame.kept.trans (Preserved.put_reg _ _ _ vol), by rw [put, if_neg (by omega), frame.dst],
    by rw [put, if_neg (by omega), frame.src], by rw [put, if_neg (by omega), frame.len]⟩

private def loaded (t : Registers) (byte : Nat) :=
  put (put (put t 6 (add (t 11) (t 5))) 7 (add (t 10) (t 5))) 6 byte

/-- The same four instructions occur in both loops. -/
private theorem body {q : Nat} (atBody : q = 49163 ∨ q = 49172) (t : Registers) :
    run 4 q t =
      .read 1 (add (add (t 11) (t 5)) 0) fun b =>
      .write 1 (add (add (t 10) (t 5)) 0) (b % 256)
        (.tail (address (q+4)) (loaded t b)) := by
  rcases atBody with rfl | rfl <;> rfl

theorem transfer {q l h : Nat} (atBody : q = 49163 ∨ q = 49172)
    (call : MoveCall domain w pc) (frame : Frame w t)
    (index : t 5 = i) (inside : i < w 12) (range : lo ≤ hi)
    (outside : w 11 + i < w 10+lo ∨ w 10+hi ≤ w 11 + i)
    (next : (i = hi ∧ l = lo ∧ h = hi+1) ∨ (i+1 = lo ∧ l = i ∧ h = hi)) :
    ∃ u, Path domain q t (copied m (w 10) (w 11) lo hi)
      (q+4) u (copied m (w 10) (w 11) l h) ∧ Frame w u ∧ u 5 = i := by
  let b := (m (w 11 + i)).toNat
  refine ⟨loaded t b, ?_, ?_, index⟩
  · apply Path.segment (fuel := 4) (by decide)
    have addressEq (x : Nat) (bound : x+w 12 ≤ 2^64) :
        add (add x i) 0 = x + i := by
      rw [add, add, Nat.mod_eq_of_lt (show x + i < 2^64 by omega), Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
    rw [body atBody, index, frame.dst, frame.src, addressEq _ call.bound, addressEq _ call.room]
    refine Reaches.load (fun p l h => call.source p (by omega) (by omega)) (source outside) ?_
    refine Reaches.store (Nat.mod_eq_of_lt (m (w 11 + i)).toNat_lt) ?_
    rw [store range next]
    exact Reaches.tail _ _ _ _
  · exact ((frame.update 6 _ (by decide)).update 7 _ (by decide)).update 6 b (by decide)

/-- With the destination below the source, only indices below i have
been written. Byte i is therefore still readable from the entry RAM. -/
theorem forward (call : MoveCall domain w pc) (count : w 12 < 2^64)
    (order : w 10 < w 11) (frame : Frame w t)
    (index : t 5 = i) (left : i+n+1 = w 12) :
    ∃ u, Path domain 49163 t (copied m (w 10) (w 11) 0 i)
      49169 u (moveBytes m (w 10) (w 11) (w 12)) ∧ Frame w u := by
  induction n using Nat.strongRecOn generalizing t i with
  | ind n ih =>
    obtain ⟨u, step, kept, old⟩ :=
      transfer (m := m) (lo := 0) (hi := i) (l := 0) (h := i+1)
        (.inl rfl) call frame index (by omega) (by omega) (by omega) (.inl ⟨rfl, rfl, rfl⟩)
    have advance : Path domain 49167 u (copied m (w 10) (w 11) 0 (i+1))
        (if i+1 < w 12 then 49163 else 49169) (put u 5 (i+1))
        (copied m (w 10) (w 11) 0 (i+1)) := by
      apply Path.segment (fuel := 2) (by decide)
      have code : run 2 49167 u =
          if add (u 5) 1 < u 12 then .tail (address 49163) (put u 5 (add (u 5) 1))
          else .tail (address 49169) (put u 5 (add (u 5) 1)) := rfl
      rw [code, old, kept.len, add, Nat.mod_eq_of_lt (by omega)]
      split <;> exact Reaches.tail _ _ _ _
    have reached := step.trans advance
    have next := kept.update 5 (i+1) (by decide)
    by_cases more : i+1 < w 12
    · rw [if_pos more] at reached
      obtain ⟨v, rest, last⟩ := ih (n-1) (by omega) next (i := i+1) rfl (by omega)
      exact ⟨_, reached.trans rest, last⟩
    rw [if_neg more] at reached
    have endAt : i+1 = w 12 := by omega
    rw [endAt, full] at reached
    rw [endAt] at next
    exact ⟨_, reached, next⟩

/-- With the destination at or above the source, only the suffix
after i has been written. This includes the identical-pointer case. -/
theorem backward (call : MoveCall domain w pc) (count : w 12 < 2^64)
    (order : w 11 ≤ w 10) (frame : Frame w t)
    (index : t 5 = i+1) (inside : i < w 12) :
    ∃ u, Path domain 49171 t (copied m (w 10) (w 11) (i+1) (w 12))
      49177 u (moveBytes m (w 10) (w 11) (w 12)) ∧ Frame w u := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    have dec : Path domain 49171 t (copied m (w 10) (w 11) (i+1) (w 12))
        49172 (put t 5 i) (copied m (w 10) (w 11) (i+1) (w 12)) := by
      apply Path.segment (fuel := 1) (by decide)
      have code : run 1 49171 t = .tail (address 49172) (put t 5 (add (t 5) (2^64-1))) := rfl
      rw [code, index, add, show (i+1 + (2^64-1)) % 2^64 = i by omega]
      exact Reaches.tail _ _ _ _
    obtain ⟨u, step, kept, old⟩ :=
      transfer (m := m) (lo := i+1) (hi := w 12) (l := i) (h := w 12) (i := i)
        (.inr rfl) call (frame.update 5 i (by decide)) rfl (by omega) (by omega)
        (by omega) (.inr ⟨rfl, rfl, rfl⟩)
    have again : Path domain 49176 u (copied m (w 10) (w 11) i (w 12))
        (if i ≠ 0 then 49171 else 49177) u (copied m (w 10) (w 11) i (w 12)) := by
      apply Path.segment (fuel := 1) (by decide)
      have code : run 1 49176 u = if u 5 ≠ 0 then .tail (address 49171) u
          else .tail (address 49177) u := rfl
      rw [code, old]
      split <;> exact Reaches.tail _ _ _ _
    have reached := (dec.trans step).trans again
    by_cases more : i ≠ 0
    · rw [if_pos more] at reached
      obtain ⟨v, rest, last⟩ := ih (i-1) (by omega) kept (by omega) (by omega)
      rw [show i-1+1 = i by omega] at rest
      exact ⟨_, reached.trans rest, last⟩
    have endAt : i = 0 := by omega
    rw [if_neg more, endAt, full] at reached
    rw [endAt]
    exact ⟨_, reached, kept⟩

/-- Both jump table entries share this body, including the zero-length
return before either pointer is dereferenced. -/
theorem bodyPath (m : RAM) (call : MoveCall domain w pc)
    (count : w 12 < 2^64) :
    ∃ q t, Path domain 49160 w m q t (moveBytes m (w 10) (w 11) (w 12)) ∧
      Frame w t ∧ libraryInsn q = some retInsn := by
  have start : Path domain 49160 w m (if w 12 = 0 then 49169 else 49161) w m := by
    apply Path.segment (fuel := 1) (by decide)
    have code : run 1 49160 w = if w 12 = 0 then .tail (address 49169) w
        else .tail (address 49161) w := rfl
    rw [code]
    split <;> exact Reaches.tail _ _ _ _
  by_cases zero : w 12 = 0
  · rw [if_pos zero] at start
    rw [← full, zero, empty]
    exact ⟨_, _, start, Frame.start _, by decide +kernel⟩
  rw [if_neg zero] at start
  have code : run 2 49161 w = if w 10 ≥ w 11 then
      .tail (address 49171) (put w 5 (add (w 12) 0))
    else .tail (address 49163) (put w 5 0) := rfl
  obtain ⟨n, len⟩ := Nat.exists_eq_succ_of_ne_zero zero
  by_cases order : w 10 ≥ w 11
  · have setup : Path domain 49161 w m 49171 (put w 5 (w 12)) m := by
      apply Path.segment (fuel := 2) (by decide)
      rw [code, if_pos order, add, Nat.add_zero, Nat.mod_eq_of_lt count]
      exact Reaches.tail _ _ _ _
    obtain ⟨t, walked, frame⟩ := backward (m := m) (i := n) call count order
      ((Frame.start w).update 5 (w 12) (by decide)) len (by omega)
    rw [show n+1 = w 12 from len.symm, empty] at walked
    exact ⟨_, _, (start.trans setup).trans walked, frame, by decide +kernel⟩
  · have setup : Path domain 49161 w m 49163 (put w 5 0) m := by
      apply Path.segment (fuel := 2) (by decide)
      rw [code, if_neg order]
      exact Reaches.tail _ _ _ _
    obtain ⟨t, walked, frame⟩ := forward (m := m) (n := n) (i := 0) call count (by omega)
      ((Frame.start w).update 5 0 (by decide)) rfl (by omega)
    rw [empty] at walked
    exact ⟨_, _, (start.trans setup).trans walked, frame, by decide +kernel⟩

theorem entry {q : Nat} (site : q = 49152 ∨ q = 49154) (call : MoveCall domain w pc)
    (fits : w 1 < 2^64) (count : w 12 < 2^64) :
    ∃ t, Path domain q w m pc t (moveBytes m (w 10) (w 11) (w 12)) ∧
      Restores w t ∧ t 10 = w 10 := by
  have jump : Path domain q w m 49160 w m := by
    apply Path.segment (fuel := 1) (by decide)
    rcases site with rfl | rfl <;> exact ⟨trivial, rfl⟩
  obtain ⟨endPC, t, walked, frame, ret⟩ := bodyPath m call count
  have saved : t 1 = w 1 := frame.kept _ (by decide)
  exact ⟨t, (jump.trans walked).trans (Path.ret ret (saved.trans call.link) (saved ▸ fits)),
    fun i _ quiet => frame.kept i quiet, frame.dst⟩

end Move

theorem move {domain w m pc} (call : Link.MoveCall domain w pc)
    (fits : w 1 < 2^64) (count : w 12 < 2^64) :
    ∃ t, Path domain 49154 w m pc t (Link.moveBytes m (w 10) (w 11) (w 12)) ∧
      Restores w t ∧ t 10 = w 10 :=
  Move.entry (.inr rfl) call fits count

theorem copy {domain w m pc} (call : Link.CopyCall domain w pc)
    (fits : w 1 < 2^64) (count : w 12 < 2^64) :
    ∃ t, Path domain 49152 w m pc t (Link.moveBytes m (w 10) (w 11) (w 12)) ∧
      Restores w t ∧ t 10 = w 10 :=
  Move.entry (.inl rfl) call.toMoveCall fits count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
