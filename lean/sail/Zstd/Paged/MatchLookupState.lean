import Zstd.Paged.MatchLookupCode
import Zstd.Paged.MatchOutput

/-! The word and doubleword shifts coincide on valid positions.
    The displacement of 384 bits subtracts the first 64 pages. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open RVSlot
variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

def Lookup.Held (l : Lookup) (w t : Registers) :=
  ∀ j, j ≤ l.x+1 ∨ l.x+4 < j → t j = w j

variable {l : Lookup} {i tape lo hi : Nat}

theorem Lookup.Held.trans (a : l.Held w t) (b : l.Held t u) : l.Held w u :=
  fun j free => (b j free).trans (a j free)

private theorem shiftSmall {k : Nat} (small : pos < 4000000) (n : k < 32) :
    rv.shift pos k = pos / 2^k := by
  have le := Nat.div_le_self pos (2^k)
  change srlw pos k = _
  rw [srlw,Nat.mod_eq_of_lt (by omega : pos < 2^32),Nat.mod_eq_of_lt n,
    Nat.shiftRight_eq_div_pow,sx,if_pos (by omega)]

theorem Lookup.prefix_values (l : Lookup) (start : w l.x = pos) (small : pos < 4000000) :
    let r := l.prefix rv w
    r (l.x+1) = pos/2048 ∧ r (l.x+2) = pos/2048 ∧ r (l.x+3) = pos/131072 ∧
    ∀ j, j ≤ l.x ∨ l.x+4 < j → r j = w j := by
  have first : l.shr rv pos 11 = pos/2048 := by
    cases l
    · exact Nat.shiftRight_eq_div_pow _ _
    exact shiftSmall small (by decide)
  have high : l.shr rv pos 17 = pos/131072 := by
    cases l
    · exact Nat.shiftRight_eq_div_pow _ _
    exact shiftSmall small (by decide)
  dsimp only [Lookup.prefix]
  rw [start,first,high,show rv.plus (pos/2048) 0 = pos/2048 from Nat.mod_eq_of_lt (by omega)]
  exact ⟨by simp [put],by simp [put],by simp [put],fun j free =>
    by
      have ne : j ≠ l.x+1 ∧ j ≠ l.x+2 ∧ j ≠ l.x+3 := by omega
      simp only [put,ne,↓reduceIte]⟩

theorem Lookup.access_values (l : Lookup) (w : Registers) (index : w (l.x+1) = i)
    (scheduled : ¬ i < 64) (small : i*2048 < 4000000) (fits : tape + offset i < 2^64) :
    let r := l.access rv w tape
    r (l.x+4) = tape + offset i ∧ r (l.x+3) = RVSlot.x i ∧ l.Held w r := by
  dsimp only [Lookup.access]
  rw [index,show rv.subWord (rv.left i 3) (rv.left i 1) = RVSlot.x i from rfl,
    show rv.shift (rv.plus (RVSlot.x i) (2^64-384)) 3 = offset i from machine_offset scheduled small,
    show rv.plus tape (offset i) = tape + offset i from Nat.mod_eq_of_lt fits]
  exact ⟨by simp [put],by simp [put],fun j free => by
    have ne : j ≠ l.x+2 ∧ j ≠ l.x+3 ∧ j ≠ l.x+4 := by omega
    simp only [put,ne,↓reduceIte]⟩

theorem Lookup.low_values (l : Lookup) (w : Registers) (lo : Nat)
    (scaled : w (l.x+3) = RVSlot.x i) (small : i*2048 < 4000000) :
    let r := l.low rv w lo
    r (l.x+2) = lo ∧ r (l.x+3) = shift i ∧ r (l.x+4) = w (l.x+4) ∧ l.Held w r := by
  unfold low
  rw [scaled,show rv.mask (RVSlot.x i) 6 = shift i from machine_shift small]
  exact ⟨by simp [put],by simp [put],by simp [put],fun j free =>
    by
    have ne : j ≠ l.x+2 ∧ j ≠ l.x+3 ∧ j ≠ l.x+4 := by omega
    simp only [put,ne,↓reduceIte]⟩

theorem Lookup.high_values (l : Lookup) (w : Registers) (byte : w (l.x+2) = lo)
    (hl : lo < 256) (hh : hi < 256) :
    let r := l.high rv w hi
    r (l.x+2) = (lo ||| (hi <<< 8)) ∧ r (l.x+3) = w (l.x+3) ∧ l.Held w r := by
  unfold high
  rw [byte,show rv.join (rv.left hi 8) lo = (lo ||| (hi <<< 8)) from (pair hl hh).1]
  exact ⟨by simp [put],by simp [put],fun j free => by
    have ne : j ≠ l.x+2 ∧ j ≠ l.x+3 ∧ j ≠ l.x+4 := by omega
    simp only [put,ne,↓reduceIte]⟩

theorem Lookup.extract_values (l : Lookup) (w : Registers) {word : Nat}
    (value : w (l.x+2) = word) (amount : w (l.x+3) = shift i) (small : word < 65536) :
    let r := l.extract rv w
    r (l.x+2) = ((word >>> shift i) &&& 63) ∧ l.Held w r := by
  have bounded : (srlw word (shift i) &&& 63) ≤ 63 := Nat.and_le_right
  have eq := machine_result (i := i) small
  rw [add,Nat.add_zero,Nat.mod_eq_of_lt (by omega)] at eq
  unfold extract
  rw [value,amount]
  exact ⟨by simp [put]; exact eq,fun j free => by
    have ne : j ≠ l.x+2 ∧ j ≠ l.x+3 ∧ j ≠ l.x+4 := by omega
    simp only [put,ne,↓reduceIte]⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
