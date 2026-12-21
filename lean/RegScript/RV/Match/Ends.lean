import RegScript.RV.Match.Copy

/-! The fixed copy paths resume at one of five link addresses.
For a two-byte width the first call has already saved the displacement
in x25. Each wider path computes it before branching to word 189. -/
namespace RegScript.RVPagedMatch
open RV64

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private def adjusts (pc width : Nat) : Prop :=
  (pc = 127 ∧ width = 32) ∨ (pc = 161 ∧ width = 16) ∨
  (pc = 171 ∧ width = 8) ∨ (pc = 181 ∧ width = 4)

private theorem links {dist n : Nat} (small : n ≤ dist ∧ n ≤ 64 ∧ 2 ≤ n) :
    adjusts (copyResume dist n) (copyWidth dist n) ∨
      (copyResume dist n = 189 ∧ copyWidth dist n = 2) := by
  have width : copyWidth dist n = RestrictedC.copyMatch.width n := if_pos small
  have resume : copyResume dist n =
      (if 32 ≤ n then 127 else if 16 ≤ n then 161 else if 8 ≤ n then 171
       else if 4 ≤ n then 181 else 189) := if_pos small
  simp only [adjusts, resume, width, RestrictedC.copyMatch, RestrictedC.MatchProgram.width, List.foldr]
  repeat' first | omega | split

private theorem adjust (m : Alu) (s : Registers) (k : Nat) {pc width : Nat}
    (site : adjusts pc width) :
    execute m code (k+2) pc s =
      execute m code k 189 (put s 25 (m.addWord (s 8) (2^64-width))) := by
  rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

private theorem ready {s : Registers} {dist n : Nat} (k : Nat) (len : s 8 = n)
    (small : n ≤ dist ∧ n ≤ 64 ∧ 2 ≤ n)
    (offset : copyResume dist n = 189 → s 25 = n-2) :
    ∃ spare, execute rv code (k+7) (copyResume dist n) s =
      execute rv code (spare+5) 189 (put s 25 (n-copyWidth dist n)) := by
  rcases links small with wider | ⟨pc, two⟩
  · refine ⟨k, ?_⟩
    have bounds := copyWidth_bound (dist := dist) (n := n) (by omega) (by omega)
    have word : rv.addWord n (2^64-copyWidth dist n) = n-copyWidth dist n := by
      change addw n _ = _
      unfold addw sx
      split <;> omega
    rw [adjust rv s (k+5) wider, len, word]
  · exact ⟨k+2, by rw [pc, two, put_same (offset pc)]⟩

private def arguments (m : Alu) (s : Registers) :=
  let t := put (put s 10 (m.plus (s 20) (s 25))) 11 (m.plus (s 21) (s 25))
  let t := put t 12 (m.plus (s 22) 0)
  put (put t 1 (auipc (address 192) 8192)) 1 (address 194)

private theorem transfer (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 189 s =
      dispatch code.length (jalrTarget (auipc (address 192) 8192) (2^64-768))
        (arguments m s) (execute m code k) := by rfl

private theorem second (s : Registers) (k : Nat) :
    execute rv code (k+5) 189 s = .tail 0x12000 (arguments rv s) := by
  rw [transfer, show code.length = 223 by decide +kernel,
    show jalrTarget (auipc (address 192) 8192) (2^64-768) = 0x12000 by decide +kernel]
  rfl

/-- After the first memcpy has returned, the second uses the same
width at the end of each span. Neither pointer addition wraps. -/
theorem end_copy {s : Registers} {k dst src dist n : Nat}
    (len : s 8 = n) (toPtr : s 20 = dst) (fromPtr : s 21 = src)
    (width : s 22 = copyWidth dist n) (small : n ≤ dist ∧ n ≤ 64 ∧ 2 ≤ n)
    (dest : dst+n ≤ 2^64) (source : src+n ≤ 2^64)
    (offset : copyResume dist n = 189 → s 25 = n-2) :
    ∃ t, execute rv code (k+7) (copyResume dist n) s = .tail 0x12000 t ∧
      t 1 = address 194 ∧ t 10 = dst+(n-copyWidth dist n) ∧
      t 11 = src+(n-copyWidth dist n) ∧ t 12 = copyWidth dist n ∧
      (∀ i, i ≠ 1 → i ≠ 10 → i ≠ 11 → i ≠ 12 → i ≠ 25 → t i = s i) := by
  obtain ⟨spare, steps⟩ := ready k len small offset
  rw [steps, second]
  have bounds := copyWidth_bound (dist := dist) (n := n) (by omega) (by omega)
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change add (s 20) (n-copyWidth dist n) = _
    rw [toPtr, add_fits (by omega)]
  · change add (s 21) (n-copyWidth dist n) = _
    rw [fromPtr, add_fits (by omega)]
  · change add (s 22) 0 = _
    rw [width, add_fits (by omega), Nat.add_zero]
  · intro i a b c d e
    simp [arguments, put, a, b, c, d, e]

end RegScript.RVPagedMatch
