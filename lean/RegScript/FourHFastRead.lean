import RegScript.FourHFlatRead
import RegScript.FourHQuickTable
import RegScript.FourHNativeBits

namespace RegScript.FourHNative
open FourHWire (Cursor Read)
open FourHQuickPrefix (reverse reverse_succ start hits)

private def advance (c : Cursor) (n : Nat) : Cursor := {c with bit := c.bit+n}

private theorem bit_at (c : Cursor) {i : Nat} (inside : i < 9) :
    peek (advance c i) 1 = peek c 9 / 2^i % 2 := by
  have eq := (peek_bit (advance c i) (w := 1) (i := 0) (by decide) (by decide)).trans
    (by simpa [advance] using (peek_bit c (w := 9) (by decide) inside).symm)
  have sm : peek (advance c i) 1 < 2 := Nat.mod_lt _ (by decide)
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt sm, decide_eq_decide] at eq
  omega

/-- A successful lookup traverses all widths before its target. Truncating
any required bit gives the same failure as the single checked bulk skip. -/
private theorem walk_hit_aux (f : FlatCode) (c : Cursor) (key : Nat) (look : key = peek c 9)
    (k left target : Nat) (before : k < target) (short : target ≤ 9)
    (enoughRows : target ≤ k+left) (hit : hits f.count key target)
    (lower : start f.count (k+1) ≤ 2*reverse k key) :
    f.walk (k+1) (reverse k key) (start f.count (k+1)) (symbolOffset f.count (k+1))
        left (advance c k) =
      if c.bit+target ≤ c.bytes.size*8 then
        some (f.symbols (symbolOffset f.count target + (reverse target key-start f.count target)),
          advance c target)
      else none := by
  induction left generalizing k with
  | zero => omega
  | succ n ih =>
    have off : k < 9 := by omega
    have bit := bit_at c off
    rw [← look] at bit
    simp only [FlatCode.walk, bind, StateT.bind]
    rw [bits_eq_peek _ (by decide)]
    by_cases backed : c.bit+k+1 ≤ c.bytes.size*8
    · have backed' : (advance c k).bit+1 ≤ (advance c k).bytes.size*8 := backed
      simp only [backed', if_true, Option.bind_some, bit, ← reverse_succ]
      have next : ({advance c k with bit := (advance c k).bit+1} : Cursor) = advance c (k+1) := by
        simp [advance, Nat.add_assoc]
      by_cases last : k+1 = target
      · subst target
        simp only [hit.2, if_true]
        have h : c.bit+(k+1) ≤ c.bytes.size*8 := by omega
        simp only [h, if_true, next, pure, StateT.pure]
        have atLeast := hit.1
        congr 3
        omega
      · have skip : ¬reverse (k+1) key < start f.count (k+1)+f.count (k+1) := by
          intro early
          have low : start f.count (k+1) ≤ reverse (k+1) key := by rw [reverse_succ]; omega
          exact last (FourHQuickPrefix.hit_unique (count := f.count) (key := key) ⟨low,early⟩ hit)
        simp only [skip, if_false, next]
        apply ih (k+1) (by omega) (by omega)
        change 2*(start f.count (k+1) + f.count (k+1)) ≤ 2*reverse (k+1) key
        omega
    · have over : ¬(advance c k).bit+1 ≤ (advance c k).bytes.size*8 := backed
      simp only [over, if_false, Option.bind_none, show ¬c.bit+target ≤ c.bytes.size*8 by omega]

def FlatCode.fast (f : FlatCode) (widths : Nat) (q : Nat → Option FourHQuickPrefix.Entry) :
    Read Nat := fun c =>
  match q (peek c 9) with
  | none => f.walk 1 0 0 0 widths c
  | some e => if c.bit+e.width ≤ c.bytes.size*8 then some (e.symbol, advance c e.width) else none

/-- A miss always uses the slow path. Sound hits alone suffice for correctness. -/
def QuickSound (f : FlatCode) (widths : Nat) (q : Nat → Option FourHQuickPrefix.Entry) : Prop :=
  ∀ key e, q key = some e →
    0 < e.width ∧ e.width ≤ 9 ∧ e.width ≤ widths ∧ hits f.count key e.width ∧
    e.symbol = f.symbols (symbolOffset f.count e.width + (reverse e.width key - start f.count e.width))

theorem fast_eq (f : FlatCode) (widths : Nat) (q : Nat → Option FourHQuickPrefix.Entry)
    (zero : f.count 0 = 0) (sound : QuickSound f widths q) :
    f.fast widths q = f.walk 1 0 0 0 widths := by
  funext c
  cases h : q (peek c 9) with
  | none => simp [FlatCode.fast, h]
  | some e =>
    obtain ⟨positive,short,depth,hit,symbol⟩ := sound _ _ h
    have result := walk_hit_aux f c _ rfl 0 widths e.width positive short (by omega) hit (by simp [start, zero])
    simpa [FlatCode.fast, h, advance, start, reverse, symbolOffset, zero, symbol] using result.symm

end RegScript.FourHNative
