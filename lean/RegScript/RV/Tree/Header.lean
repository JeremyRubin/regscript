import RegScript.RV.Load.Width
import RegScript.EntropyPrograms

namespace RegScript.RVReadLiterals.Fresh
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1300000

/-- The header is loaded as a signed byte. Negative values select
direct weights. Nonnegative values give the byte count for FSE. -/
private theorem header_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+5) 85 s =
      .read 1 (a.plus (s 14) 0) fun b =>
      .read 8 (a.plus (s 10) 0) fun work =>
        let signed := a.signed 8 b
        let ptr := a.plus (s 14) 1
        let left := a.plus (s 20) (2^64-1)
        let t := put (put (put (put s 18 signed) 9 work) 19 ptr) 20 left
        if a.signedKey signed < a.signedKey 0 then execute a code k 201 t
        else execute a code k 90 t := by rfl

private theorem fse_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 90 s =
      if s 20 < s 18 then execute a code k 127 s else execute a code k 91 s := by rfl

private theorem direct_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 201 s =
      let byte := a.mask (s 18) 255
      let rounded := a.plus byte (2^64-126)
      let size := a.shift rounded 1
      let t := put (put (put s 11 byte) 12 rounded) 18 size
      if s 20 < size then execute a code k 127 t else execute a code k 205 t := by rfl

def extent (b : Nat) :=
  if huffmanProgram.directAt ≤ b then huffmanProgram.directBytes (b-huffmanProgram.bias) else b

private theorem header_values : ∀ x : Fin 256,
    let b := x.val
    let signed := rv.signed 8 b
    (rv.signedKey signed < rv.signedKey 0 ↔ huffmanProgram.directAt ≤ b) ∧
    (huffmanProgram.directAt ≤ b →
      rv.mask signed 255 = b ∧ rv.shift (rv.plus b (2^64-126)) 1 = extent b) ∧
    (¬huffmanProgram.directAt ≤ b → signed = extent b) := by decide +kernel

/-- Register values needed for both weight encodings and the shared
table construction. No scratch memory has been written yet. -/
structure Header (s t : Registers) (src len work b : Nat) : Prop where
  workPtr : t 9 = work
  ptr : t 19 = src+1
  left : t 20 = len-1
  size : t 18 = extent b
  byte : huffmanProgram.directAt ≤ b → t 11 = b
  same : ∀ i, fixed i ∨ i = 2 ∨ i = 8 ∨ i = 10 ∨ i = 13 → t i = s i

theorem drive_header {s : Registers} {m : RAM} {src len work b : Nat} (k : Nat)
    (ptr : s 14 = src) (size : s 20 = len) (nonempty : 0 < len) (fits : src+len < 2^64)
    (frame : s 10 < 2^64) (stored : readLE m 8 (s 10) = work)
    (head : readLE m 1 src = b) :
    let pc := if len-1 < extent b then 127 else if huffmanProgram.directAt ≤ b then 205 else 91
    ∃ j t, k ≤ j ∧ (execute rv code (k+9) 85 s).drive m = (execute rv code j pc t).drive m ∧
      Header s t src len work b := by
  intro pc
  have byte : b < 256 := head ▸ read_fits m 1 src
  obtain ⟨branch, direct, encoded⟩ := header_values ⟨b, byte⟩
  let u := put (put (put (put s 18 (rv.signed 8 b)) 9 work) 19 (src+1)) 20 (len-1)
  have dec : rv.plus len (2^64-1) = len-1 := by
    change (len+(2^64-1))%2^64 = _
    omega
  have start := header_step rv s (k+4)
  rw [ptr, size, dec, show rv.plus src 0 = src from Nat.mod_eq_of_lt (by omega),
    show rv.plus src 1 = src+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (s 10) 0 = s 10 from Nat.mod_eq_of_lt frame] at start
  have step := congrArg (fun t : Trace => t.drive m) start
  dsimp only at step
  rw [Trace.drive, head, Trace.drive, stored] at step
  have keep (i : Nat) (hi : fixed i ∨ i = 2 ∨ i = 8 ∨ i = 10 ∨ i = 13) : u i = s i := by
    unfold fixed at hi
    simp only [u, put, if_neg (show i ≠ 9 by omega), if_neg (show i ≠ 18 by omega),
      if_neg (show i ≠ 19 by omega), if_neg (show i ≠ 20 by omega)]
  by_cases high : huffmanProgram.directAt ≤ b
  · obtain ⟨mask, width⟩ := direct high
    let v := put (put (put u 11 b) 12 (rv.plus b (2^64-126))) 18 (extent b)
    refine ⟨k, v, Nat.le_refl _, ?_, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    · have chosen := direct_step rv u k
      dsimp only at chosen
      rw [show u 18 = rv.signed 8 b from rfl, show u 20 = len-1 from rfl, mask, width] at chosen
      rw [step, if_pos (branch.mpr high), chosen]
      unfold pc
      rw [if_pos high]
      by_cases short : len-1 < extent b
      · rw [if_pos short, if_pos short]
      · rw [if_neg short, if_neg short]
    intro i hi
    have h := keep i hi
    unfold fixed at hi
    simp only [v, put, if_neg (show i ≠ 11 by omega), if_neg (show i ≠ 12 by omega),
      if_neg (show i ≠ 18 by omega), h]
  · have width : u 18 = extent b := encoded high
    refine ⟨k+3, u, by omega, ?_, rfl, rfl, rfl, width, fun h => (high h).elim, keep⟩
    have chosen := fse_step rv u (k+3)
    rw [width, show u 20 = len-1 from rfl] at chosen
    rw [step, if_neg (mt branch.mp high), chosen]
    unfold pc
    rw [if_neg high]
    by_cases short : len-1 < extent b
    · rw [if_pos short, if_pos short]
    · rw [if_neg short, if_neg short]

end RegScript.RVReadLiterals.Fresh
