import RegScript.RV.Match.Context

/-! Follow emit_paged_match from its clipped length to the first
external memcpy. Link addresses distinguish the seed-and-double path
from the five possible two-end copies. -/
namespace RegScript.RVPagedMatch
open RV64 RestrictedC

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private abbrev smallCopy (dist n : Nat) :=
  n ≤ dist ∧ n ≤ copyMatch.maximum ∧ copyMatch.minimum ≤ n

def copyWidth (dist n : Nat) :=
  if smallCopy dist n then copyMatch.width n else min dist n

theorem copyWidth_bound {dist n : Nat} (d : 0 < dist) (h : 0 < n) :
    0 < copyWidth dist n ∧ copyWidth dist n ≤ min dist n := by
  simp only [copyWidth, smallCopy, copyMatch, MatchProgram.width, List.foldr]
  repeat' first | omega | split

def copyResume (dist n : Nat) :=
  if smallCopy dist n then
    if 32 ≤ n then 127 else if 16 ≤ n then 161 else if 8 ≤ n then 171
    else if 4 ≤ n then 181 else 189
  else 137

def CopyRequest (caller : Registers) (f out remain dst src dist n : Nat) : Trace → Prop
  | .tail target r =>
    target = 0x12000 ∧ r 10 = dst ∧ r 11 = src ∧ r 12 = copyWidth dist n ∧
      r 1 = address (copyResume dist n) ∧ r 22 = r 12 ∧
      r 8 = n ∧ r 9 = dist ∧ r 20 = dst ∧ r 21 = src ∧
      (copyResume dist n = 189 → r 25 = n-2) ∧ CopyFrame caller f out remain r
  | _ => False

/-- Returning via the recorded link would resume inside this image. -/
theorem copyResume_valid (dist n : Nat) :
    copyResume dist n < code.length ∧ address (copyResume dist n) < 2^64 := by
  have upper : copyResume dist n ≤ 189 := by
    unfold copyResume
    split <;> repeat' first | decide | split
  have size : 189 < code.length := by decide +kernel
  unfold address origin
  omega

private def transfer (m : Alu) (k : Nat) (s : Registers) (pc : Nat) : Trace :=
  let t := put s 1 (auipc (address (pc-2)) 8192)
  dispatch code.length (jalrTarget (t 1) (2^64-(pc-2)*4)) (put t 1 (address pc)) (execute m code k)

private def fixed (m : Alu) (k : Nat) (s : Registers) (width pc : Nat) :=
  let t := put (put s 12 (m.plus 0 width)) 22 (m.plus 0 width)
  transfer m k (put (put t 10 (m.plus (s 20) 0)) 11 (m.plus (s 21) 0)) pc

private def seed (m : Alu) (k : Nat) (s : Registers) :=
  let t := put (put s 10 (m.plus (s 20) 0)) 11 (m.plus (s 21) 0)
  transfer m k (put t 12 (m.plus (s 22) 0)) 137

private theorem seed_path (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+8) 129 s =
      let t := put s 22 (m.plus (s 9) 0)
      if s 9 < s 8 then seed m (k+1) t else seed m k (put t 22 (m.plus (s 8) 0)) := by rfl

private theorem fixed_path (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+14) 119 s =
      let t := put s 10 (m.plus 0 32)
      if s 8 < m.plus 0 32 then
        let u := put t 10 (m.plus 0 16)
        if s 8 < m.plus 0 16 then
          let v := put u 10 (m.plus 0 8)
          if s 8 < m.plus 0 8 then
            let w := put v 10 (m.plus 0 4)
            if s 8 < m.plus 0 4 then fixed m k w 2 189 else fixed m k w 4 181
          else fixed m (k+2) v 8 171
        else fixed m (k+4) u 16 161
      else fixed m (k+6) t 32 127 := by rfl

private theorem choose_path (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 116 s =
      if s 9 < s 8 then execute m code (k+2) 129 s else
      let t := put s 25 (m.addWord (s 8) (2^64-2))
      if s 24 < m.addWord (s 8) (2^64-2) then execute m code k 129 t
      else execute m code k 119 t := by rfl

private theorem outside (s : Registers) (next : Nat → Registers → Trace) :
    dispatch code.length 0x12000 s next = .tail 0x12000 s := by
  have size : code.length = 223 := by decide +kernel
  rw [size]
  rfl

private theorem jump_memcpy (m : Alu) (k : Nat) (s : Registers) (pc : Nat)
    (link : pc = 127 ∨ pc = 137 ∨ pc = 161 ∨ pc = 171 ∨ pc = 181 ∨ pc = 189) :
    transfer m k s pc =
      .tail 0x12000 (put (put s 1 (auipc (address (pc-2)) 8192)) 1 (address pc)) := by
  have dest : jalrTarget (auipc (address (pc-2)) 8192) (2^64-(pc-2)*4) = 0x12000 := by
    rcases link with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  unfold transfer
  dsimp only [put]
  rw [if_pos rfl, dest, outside]

private theorem word_bound {n : Nat} (lo : 0 < n) (hi : n ≤ 2048) :
    62 < addw n (2^64-2) ↔ ¬ (n ≤ 64 ∧ 2 ≤ n) := by
  unfold addw sx
  split <;> omega

private theorem two_offset (s : Registers) {n : Nat} (small : n ≤ 64 ∧ 2 ≤ n) :
    put s 25 (addw n (2^64-2)) 25 = n-2 := by
  rw [put, if_pos rfl]
  unfold addw sx
  split <;> omega

private theorem plus_zero {x y : Nat} (eq : x = y) (fits : y < 2^64) :
    rv.plus x 0 = y := by
  change add x 0 = y
  rw [eq, add_fits fits, Nat.add_zero]

private theorem fixed_ok {caller s : Registers} {f out remain k w pc dst src dist n : Nat}
    (dest : dst < 2^64) (source : src < 2^64)
    (len : s 8 = n) (offset : s 9 = dist) (toPtr : s 20 = dst) (fromPtr : s 21 = src)
    (width : w = copyWidth dist n) (link : pc = copyResume dist n) (fits : w < 2^64)
    (delta : pc = 189 → s 25 = n-2) (frame : CopyFrame caller f out remain s) :
    (fixed rv k s w pc).reaches [] (CopyRequest caller f out remain dst src dist n) := by
  have site : pc = 127 ∨ pc = 137 ∨ pc = 161 ∨ pc = 171 ∨ pc = 181 ∨ pc = 189 := by
    rw [link]
    unfold copyResume
    repeat' first | omega | split
  rw [fixed, jump_memcpy _ _ _ _ site]
  have value : rv.plus 0 w = w := by
    change add 0 w = w
    rw [add_fits (by omega), Nat.zero_add]
  refine ⟨rfl, plus_zero toPtr dest, plus_zero fromPtr source, value.trans width,
    congrArg address link, rfl, len, offset, toPtr, fromPtr, (fun h => delta (link.trans h)), ?_⟩
  repeat first | exact frame | refine CopyFrame.write ?_ (by decide)

private theorem seed_ok {caller s : Registers} {f out remain k dst src dist n : Nat}
    (seeded : ¬smallCopy dist n)
    (dest : dst < 2^64) (source : src < 2^64)
    (len : s 8 = n) (offset : s 9 = dist) (toPtr : s 20 = dst) (fromPtr : s 21 = src)
    (count : s 22 = min dist n) (fits : min dist n < 2^64)
    (frame : CopyFrame caller f out remain s) :
    (seed rv k s).reaches [] (CopyRequest caller f out remain dst src dist n) := by
  rw [seed, jump_memcpy _ _ _ _ (by decide)]
  have w := plus_zero count fits
  have width : copyWidth dist n = min dist n := if_neg seeded
  have link : copyResume dist n = 137 := if_neg seeded
  refine ⟨rfl, plus_zero toPtr dest, plus_zero fromPtr source, w.trans width.symm,
    congrArg address link.symm, count.trans w.symm, len, offset, toPtr, fromPtr,
    (fun h => False.elim (by omega)), ?_⟩
  repeat first | exact frame | refine CopyFrame.write ?_ (by decide)

private theorem fixed_call {caller s : Registers} {f out remain k dst src dist n : Nat}
    (small : smallCopy dist n) (delta : s 25 = n-2)
    (dest : dst < 2^64) (source : src < 2^64)
    (len : s 8 = n) (offset : s 9 = dist) (toPtr : s 20 = dst) (fromPtr : s 21 = src)
    (frame : CopyFrame caller f out remain s) :
    (execute rv code (k+14) 119 s).reaches [] (CopyRequest caller f out remain dst src dist n) := by
  rw [fixed_path]
  dsimp only
  rw [len, show rv.plus 0 32 = 32 by rfl, show rv.plus 0 16 = 16 by rfl,
    show rv.plus 0 8 = 8 by rfl, show rv.plus 0 4 = 4 by rfl]
  repeat' split
  all_goals
    refine fixed_ok dest source ?_ ?_ ?_ ?_ ?_ ?_ (by decide) ?_
      (by repeat first | exact frame | refine CopyFrame.write ?_ (by decide))
    all_goals first | exact fun _ => delta | exact len | exact offset | exact toPtr | exact fromPtr | skip
  all_goals simp only [copyWidth, copyResume, if_pos small, copyMatch, MatchProgram.width, List.foldr]
  all_goals repeat' first | omega | split

private theorem seed_call {caller s : Registers} {f out remain k dst src dist n : Nat}
    (seeded : ¬smallCopy dist n)
    (clipped : n ≤ 2048) (window : dist ≤ 16384)
    (dest : dst < 2^64) (source : src < 2^64)
    (len : s 8 = n) (offset : s 9 = dist) (toPtr : s 20 = dst) (fromPtr : s 21 = src)
    (frame : CopyFrame caller f out remain s) :
    (execute rv code (k+8) 129 s).reaches [] (CopyRequest caller f out remain dst src dist n) := by
  rw [seed_path]
  dsimp only
  rw [offset, len, plus_zero (x := dist) rfl (by omega), plus_zero (x := n) rfl (by omega)]
  split
  · exact seed_ok (s := put s 22 dist) seeded dest source len offset toPtr fromPtr
      (show dist = min dist n by omega) (by omega) (frame.write (by decide))
  · exact seed_ok (s := put (put s 22 dist) 22 n) seeded dest source len offset toPtr fromPtr
      (show n = min dist n by omega) (by omega) ((frame.write (by decide)).write (by decide))

private theorem branch {p : Prop} [Decidable p] {yes no : Trace} {finish : Trace → Prop}
    (taken : p → yes.reaches [] finish) (skip : ¬p → no.reaches [] finish) :
    (if p then yes else no).reaches [] finish := by
  split <;> first | apply taken; assumption | apply skip; assumption

/-- From the clipped fragment to the first external transfer.
No reads or writes occur before the memcpy call. -/
theorem first_copy {caller s : Registers} {f out remain k dst src dist n : Nat}
    (positive : 0 < n) (clipped : n ≤ 2048) (window : dist ≤ 16384)
    (dest : dst < 2^64) (source : src < 2^64)
    (len : s 8 = n) (offset : s 9 = dist) (toPtr : s 20 = dst) (fromPtr : s 21 = src)
    (frame : CopyFrame caller f out remain s) :
    (execute rv code (k+17) 116 s).reaches [] (CopyRequest caller f out remain dst src dist n) := by
  rw [choose_path rv s (k+14), offset, len]
  refine branch ?_ ?_
  · intro more
    exact seed_call (k := k+8) (fun h => Nat.not_le.mpr more h.1)
      clipped window dest source len offset toPtr fromPtr frame
  intro more
  dsimp only
  rw [frame.limit, show rv.addWord = addw from rfl]
  let t := put s 25 (addw n (2^64-2))
  have kept : CopyFrame caller f out remain t := frame.write (by decide)
  refine branch ?_ ?_
  · intro large
    have invalid := (word_bound positive clipped).mp large
    exact seed_call (s := t) (k := k+6) (fun h => invalid h.2)
      clipped window dest source len offset toPtr fromPtr kept
  · intro large
    have size := Classical.byContradiction (mt (word_bound positive clipped).mpr large)
    have delta := two_offset s (n := n) size
    exact fixed_call (s := t) (k := k) ⟨Nat.le_of_not_gt more, size⟩ delta
      dest source len offset toPtr fromPtr kept

end RegScript.RVPagedMatch
