import RegScript.RV.Emit.PagedRaw
import RegScript.RV.Emit.Rename
import RegScript.RV.Copy.Start
import RegScript.RV.Copy.Window

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (AtGroup move plus_fits startMem)

set_option maxRecDepth 16384
set_option maxHeartbeats 700000

variable {r s : Registers} {m : RAM}
  {f out lit remaining n dst stream pending avail left bits : Nat}

private theorem coded_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 92 s =
      .read 4 (a.plus (s 9) 88) fun avail =>
        execute a code k 98 (put (put s 14 (a.signed 32 avail)) 11 (a.plus (s 20) 0)) := by rfl

/-- Start a coded piece with a fresh pending count in x11. The
original piece length in x20 survives every stream switch. -/
theorem drive_paged_coded (k : Nat) (loop : Loop r f out lit remaining s)
    (piece : s 20 = n) (target : s 10 = dst)
    (record : lit+92 ≤ 2^64) (small : n < 2^31) (bound : avail < 2^31)
    (availAt : readLE m 4 (lit+88) = avail) :
    ∃ t, (execute rv code (k+3) 92 s).drive m = (execute rv code k 98 t).drive m ∧
      Loop r f out lit remaining t ∧ t 20 = n ∧ t 10 = dst ∧ t 11 = n ∧ t 14 = avail := by
  have sign : rv.signed 32 avail = avail := if_pos bound
  refine ⟨put (put s 14 avail) 11 n, ?_, (loop.scratch (by decide)).scratch (by decide),
    piece, target, rfl, rfl⟩
  rw [coded_step, loop.ptr, plus_fits (by omega), piece, move (by omega),
    Trace.drive, availAt, sign]

private theorem count_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 98 s =
      let count := a.addWord (s 11) 0
      let t := put s 12 count
      if count < s 14 then execute a code (k+1) 101 t
      else execute a code k 101 (put t 12 (a.plus (s 14) 0)) := by rfl

private theorem select_count (k : Nat) (request : s 11 = pending) (available : s 14 = avail)
    (small : pending < 2^31) (bound : avail < 2^31) :
    ∃ j t, k ≤ j ∧ execute rv code (k+3) 98 s = execute rv code j 101 t ∧
      t 12 = min pending avail ∧ ∀ i, i ≠ 12 → t i = s i := by
  have sign : rv.addWord pending 0 = pending := by
    change addw pending 0 = pending
    rw [addw, Nat.add_zero, Nat.mod_eq_of_lt (by omega), sx, if_pos small]
  rw [count_step, request, available, sign, move (by omega)]
  by_cases short : pending < avail
  · rw [if_pos short, Nat.min_eq_left (by omega)]
    exact ⟨k+1, put s 12 pending, by omega, rfl, rfl, fun i other => if_neg other⟩
  · rw [if_neg short, Nat.min_eq_right (by omega)]
    refine ⟨k, put (put s 12 pending) 12 avail, by omega, rfl, rfl, ?_⟩
    intro i other
    rw [put, if_neg other, put, if_neg other]

private def debited (a : Alu) (s : Registers) (stream left : Nat) :=
  let t := put (put s 13 stream) 15 (a.signed 32 left)
  let t := put (put t 14 (a.subWord (s 14) (s 12))) 13 (a.left stream 4)
  let t := put t 15 (a.subWord (a.signed 32 left) (s 12))
  put t 13 (a.plus (s 9) (a.left stream 4))

private theorem prepare_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+9) 101 s =
      .read 4 (a.plus (s 9) 80) fun stream =>
      .read 4 (a.plus (s 9) 12) fun left =>
      .write 4 (a.plus (s 9) 88) (a.low (a.subWord (s 14) (s 12))) <|
      .write 4 (a.plus (s 9) 12) (a.low (a.subWord (a.signed 32 left) (s 12))) <|
        let t := debited a s stream left
        if s 12 = 0 then execute a code k 185 t else execute a code k 110 t := by rfl

private theorem bits_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 110 s =
      .read 4 (a.plus (s 13) 24) fun bits =>
        execute a code k 112 (put (put s 15 (a.signed 32 bits)) 14 (a.plus (s 12) 0)) := by rfl

private theorem sub_low {x y : Nat} (le : y ≤ x) (small : x < 2^31) :
    rv.low (rv.subWord x y) = x-y := by
  change subw x y % 2^32 = _
  rw [subw, sx, if_pos (by omega)]
  omega

private theorem prepare_group {count : Nat} (k : Nat) (ptr : s 9 = lit)
    (available : s 14 = avail) (take : s 12 = count) (positive : 0 < count)
    (record : lit+92 ≤ 2^64) (fit : count ≤ avail) (needed : count ≤ left)
    (bound : avail < 2^31) (total : left < 2^31)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left) :
    (execute rv code (k+9) 101 s).drive m =
      (execute rv code k 110 (debited rv s stream left)).drive (startMem m lit avail left count) := by
  have addr (i : Nat) (hi : i ≤ 88) : rv.plus (s 9) i = lit+i := by
    rw [ptr, plus_fits (by omega)]
  have sign : rv.signed 32 left = left := if_pos total
  rw [prepare_step, addr 80 (by decide), addr 12 (by decide), addr 88 (by decide), Trace.drive,
    streamAt, Trace.drive, leftAt, available, take, sign, sub_low fit bound, sub_low needed total,
    Trace.drive, Trace.drive]
  dsimp only
  rw [if_neg (Nat.ne_of_gt positive)]
  rfl

private theorem enter_group {count : Nat} (k : Nat) (addr : s 13 = lit+16*stream)
    (take : s 12 = count) (record : lit+92 ≤ 2^64) (index : stream < 4) (small : count < 2^31)
    (bitsAt : readLE m 4 (lit+16*stream+24) = bits) :
    (execute rv code (k+2) 110 s).drive m =
      (execute rv code k 112 (put (put s 15 (rv.signed 32 bits)) 14 count)).drive m := by
  rw [bits_step, addr, plus_fits (by omega), Trace.drive, bitsAt, take, move (by omega)]

private theorem project_group {count ptr : Nat} (loop : Loop r f out lit remaining s)
    (position : s 13 = ptr) (pending : s 14 = count) (cursor : s 15 = rv.signed 32 bits)
    (target : s 10 = dst) :
    AtGroup (Site.project .paged s) ptr (r 10) dst count bits :=
  ⟨position, pending, cursor, loop.source, target, loop.small, loop.bits,
    loop.offset, loop.width⟩

private theorem debit_preserves (a : Alu) (u : Registers) (stream left i : Nat)
    (hi : i < 13 ∨ 15 < i) : debited a u stream left i = u i := by
  simp only [debited, put, if_neg (show i ≠ 13 by omega), if_neg (show i ≠ 14 by omega),
    if_neg (show i ≠ 15 by omega)]

private theorem group_registers {u v : Registers} {count : Nat} (loop : Loop r f out lit remaining s)
    (piece : s 20 = n) (target : s 10 = dst) (request : s 11 = pending)
    (take : u 12 = count) (kept : ∀ i, i ≠ 12 → u i = s i)
    (saved : ∀ i, i < 13 ∨ 15 < i → v i = u i)
    (page : v 13 = lit+16*stream) :
    let t := put (put v 15 (rv.signed 32 bits)) 14 count
    Loop r f out lit remaining t ∧ t 20 = n ∧ t 11 = pending ∧ t 12 = count ∧
      AtGroup (Site.project .paged t) (lit+16*stream) (r 10) dst count bits := by
  intro t
  have stable (i : Nat) (hi : i < 12 ∨ 15 < i) : t i = s i := by
    unfold t
    rw [put, if_neg (by omega), put, if_neg (by omega), saved i (by omega), kept i (by omega)]
  have body : Loop r f out lit remaining t := by
    apply loop.host
    intro i _ fixed
    exact stable i (by simp [volatile] at fixed; omega)
  exact ⟨body, (stable 20 (by decide)).trans piece, (stable 11 (by decide)).trans request,
    (saved 12 (by decide)).trans take, project_group body page rfl rfl ((stable 10 (by decide)).trans target)⟩

/-- Debit the selected segment and the total before reading its bit
cursor. The register assignment at word 112 corresponds to the common
Huffman group loop under the checked paged register permutation. -/
theorem drive_paged_start (k : Nat) (loop : Loop r f out lit remaining s)
    (piece : s 20 = n) (target : s 10 = dst) (request : s 11 = pending)
    (available : s 14 = avail) (record : lit+92 ≤ 2^64) (index : stream < 4)
    (more : 0 < pending) (live : 0 < avail) (needed : pending ≤ left)
    (bound : avail < 2^31) (total : left < 2^31)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (bitsAt : readLE m 4 (lit+16*stream+24) = bits) :
    let count := min pending avail
    ∃ j t, k ≤ j ∧
      (execute rv code (k+14) 98 s).drive m =
        (execute rv code j 112 t).drive (startMem m lit avail left count) ∧
      Loop r f out lit remaining t ∧ t 20 = n ∧ t 11 = pending ∧ t 12 = count ∧
      AtGroup (Site.project .paged t) (lit+16*stream) (r 10) dst count bits := by
  intro count
  obtain ⟨fuel, u, ge, start, take, kept⟩ :=
    select_count (k+11) request available (by omega) bound
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j+11 := ⟨fuel-11, by omega⟩
  have ptr : u 9 = lit := (kept 9 (by decide)).trans loop.ptr
  let v := debited rv u stream left
  have page : v 13 = lit+16*stream := by
    change add (u 9) (slli stream 4) = _
    rw [ptr, slli, Nat.shiftLeft_eq]
    unfold add
    omega
  have safe := debit_preserves rv u stream left
  refine ⟨j, put (put v 15 (rv.signed 32 bits)) 14 count, by omega, ?_,
    group_registers loop piece target request take kept safe page⟩
  have first := prepare_group (j+2) ptr ((kept 14 (by decide)).trans available) take
    (by omega) record (Nat.min_le_right ..) (by omega) bound total streamAt leftAt
  have read : readLE (startMem m lit avail left count) 4 (lit+16*stream+24) = bits :=
    (startMem.read (by omega) (by omega)).trans bitsAt
  rewrite [start, first]
  exact enter_group j page ((safe 12 (by decide)).trans take) record index (by omega) read

end RegScript.RVEmitLiterals
