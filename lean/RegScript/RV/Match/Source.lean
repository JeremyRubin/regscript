import RegScript.RV.Match.Owner

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

private theorem source_word {pos dist : Nat} (small : pos < 4000000) (valid : dist ≤ pos) :
    rv.subWord pos dist = pos-dist := by
  change subw _ _ = _
  unfold subw sx
  rw [show (pos+2^64-dist)%2^32 = pos-dist by omega, if_pos (by omega)]

private theorem source_page {v : Nat} (small : v < 4000000) :
    rv.shift v 11 = v/2048 ∧ rv.shift v 17 = v/131072 := by
  change srlw v 11 = _ ∧ srlw v 17 = _
  unfold srlw sx
  rw [Nat.mod_eq_of_lt (by omega : v < 2^32), Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show 2 ^ (11 % 32) = 2048 by decide,
    show 2 ^ (17 % 32) = 131072 by decide, if_pos (by omega), if_pos (by omega)]
  exact ⟨rfl, rfl⟩

private theorem early (v : Nat) : v/131072 = 0 ↔ v/2048 < 64 := by
  omega

private theorem prep_keep (s : Registers) : Unchanged s (sourcePrep rv s) 12 16 := by
  unfold sourcePrep
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

private theorem prep_value (m : Alu) (s : Registers) :
    sourcePrep m s 12 = m.subWord (s 10) (s 9) := rfl

private theorem prep_src (m : Alu) (s : Registers) :
    sourcePrep m s 13 = m.shift (m.subWord (s 10) (s 9)) 11 := rfl

private theorem selector {s : Registers} {out start i k : Nat} {body physical h}
    {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : i*Native.page < h.size)
    (record : out+160 ≤ 2^64) (backing : start+h.tape.length ≤ 2^64)
    (arg : s 18 = out) (threshold : s 23 = 3)
    (page : rv.shift (rv.subWord (s 10) (s 9)) 11 = i)
    (first : rv.shift (rv.subWord (s 10) (s 9)) 17 = 0 ↔ i < 64)
    (initial : sourcePrep rv s 14 = i)
    (after : ∀ n t, k ≤ n → Unchanged (sourcePrep rv s) t 14 16 →
      t 14 = pageSlot wordRead (schedule h) i →
      (execute rv code n 91 t).reaches rest finish) :
    (execute rv code (k+20) 71 s).reaches (events (schedule h) out start i ++ rest) finish := by
  have branch := sourcePick rv s k
  dsimp only at branch
  rw [arg, threshold, page] at branch
  rw [branch]
  exact @pick_eq (sourcePrep rv s) 14 out i (rv.shift (rv.subWord (s 10) (s 9)) 17) start k
    (fun n => execute rv code n 91) rest finish body physical h
    ok present record backing initial first after

private theorem prep_initial (m : Alu) (s : Registers) :
    sourcePrep m s 14 = m.plus (m.shift (m.subWord (s 10) (s 9)) 11) 0 := rfl

private theorem selected {s p : Registers} {v i slot k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (before : Unchanged s p 12 16) (value : p 12 = v) (index : p 13 = i)
    (next : ∀ n t, k ≤ n → Unchanged s t 12 16 →
      t 12 = v → t 13 = i → t 14 = slot → (execute rv code n 91 t).reaches rest finish)
    (n : Nat) (t : Registers)
    (fuel : k ≤ n) (keep : Unchanged p t 14 16) (choice : t 14 = slot) :
    (execute rv code n 91 t).reaches rest finish :=
  next n t fuel (before.then keep (by decide)) ((keep 12 (by decide)).trans value)
    ((keep 13 (by decide)).trans index) choice

/-- Word subtraction and shifts identify the source byte and page.
Admission bounds justify using their natural number counterparts. -/
theorem source {s : Registers} {out start pos dist k : Nat}
    {body physical h} {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos < h.size)
    (valid : dist ≤ pos) (record : out+160 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (arg : s 18 = out) (threshold : s 23 = 3) (cursor : s 10 = pos) (offset : s 9 = dist)
    (next : ∀ n t, k ≤ n → Unchanged s t 12 16 →
      t 12 = pos-dist → t 13 = (pos-dist)/2048 →
      t 14 = pageSlot wordRead (schedule h) ((pos-dist)/2048) →
      (execute rv code n 91 t).reaches rest finish) :
    (execute rv code (k+20) 71 s).reaches
      (events (schedule h) out start ((pos-dist)/2048) ++ rest) finish := by
  have small := Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1
  have page : (pos-dist)/2048*Native.page < h.size := by
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)) present
  have subEq : rv.subWord (s 10) (s 9) = pos-dist := by
    rw [cursor, offset, source_word small valid]
  obtain ⟨low, high⟩ := source_page (v := pos-dist) (by omega)
  have lower : rv.shift (rv.subWord (s 10) (s 9)) 11 = (pos-dist)/2048 := by rw [subEq, low]
  have upper : rv.shift (rv.subWord (s 10) (s 9)) 17 = (pos-dist)/131072 := by rw [subEq, high]
  have first : rv.shift (rv.subWord (s 10) (s 9)) 17 = 0 ↔ (pos-dist)/2048 < 64 := by
    rw [upper, early]
  have plus : rv.plus ((pos-dist)/2048) 0 = (pos-dist)/2048 := add_fits (by omega)
  have initial := (prep_initial rv s).trans ((congrArg (fun x => rv.plus x 0) lower).trans plus)
  have after := @selected s (sourcePrep rv s) (pos-dist) ((pos-dist)/2048)
    (pageSlot wordRead (schedule h) ((pos-dist)/2048)) k rest finish (prep_keep s)
    ((prep_value rv s).trans subEq) ((prep_src rv s).trans lower) next
  exact @selector s out start ((pos-dist)/2048) k body physical h rest finish
    ok page record backing arg threshold lower first initial after

end RegScript.RVPagedMatch
