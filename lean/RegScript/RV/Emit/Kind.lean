import RegScript.RV.Emit.PagedRaw

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (plus_fits)

set_option maxRecDepth 16384

private theorem kind_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 76 s =
      .read 4 (a.plus (s 9) 8) fun kind =>
        let mode := a.signed 32 kind
        let t := put (put s 12 mode) 10 (a.plus (s 11) (s 10))
        if mode = 0 then execute a code (k+1) 86 t
        else if mode ≠ s 21 then execute a code k 92 t
        else execute a code k 80 t := by rfl

/-- The literal kind selects the raw, repeated or Huffman path.
All three receive the current page base plus the in-page byte offset.
The raw branch skips the second comparison and saves one instruction. -/
theorem drive_kind {r s : Registers} {m : RAM}
    {f out lit remaining n base low kind : Nat}
    (k : Nat) (loop : Loop r f out lit remaining s) (piece : s 20 = n)
    (page : s 11 = base) (offset : s 10 = low)
    (record : lit+16 ≤ 2^64) (fits : base+low < 2^64)
    (mode : readLE m 4 (lit+8) = kind) :
    ∃ t, (execute rv code (k+4) 76 s).drive m =
        (execute rv code (if kind = 0 then k+1 else k)
          (if kind = 0 then 86 else if kind = 1 then 80 else 92) t).drive m ∧
      Loop r f out lit remaining t ∧ t 20 = n ∧ t 10 = base+low ∧ t 12 = sx 32 kind := by
  have zero : rv.signed 32 kind = 0 ↔ kind = 0 := by
    change sx 32 kind = 0 ↔ _
    unfold sx
    split <;> omega
  have one : rv.signed 32 kind ≠ 1 ↔ kind ≠ 1 := by
    change sx 32 kind ≠ 1 ↔ _
    unfold sx
    split <;> omega
  refine ⟨put (put s 12 (sx 32 kind)) 10 (base+low), ?_,
    (loop.scratch (by decide)).scratch (by decide), piece, rfl, rfl⟩
  rw [kind_step, loop.ptr, plus_fits (by omega), Trace.drive, mode, page, offset,
    plus_fits fits, loop.one]
  simp only [zero, one]
  by_cases raw : kind = 0
  · rw [if_pos raw, if_pos raw, if_pos raw]
    rfl
  · rw [if_neg raw, if_neg raw, if_neg raw]
    by_cases repeatMode : kind = 1
    · rw [if_neg (fun h : kind ≠ 1 => h repeatMode), if_pos repeatMode]
      rfl
    · rw [if_pos repeatMode, if_neg repeatMode]
      rfl

end RegScript.RVEmitLiterals
