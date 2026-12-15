import RegScript.FourHCodeSource
import RegScript.FourHNativeCode
import RegScript.FourHNativeTables

/-! Values returned by the native Huffman reader before the caller tests
its sticky validity flag. A truncated read can choose a padded quick entry,
reach a packed symbol, or exhaust the slow loop and return zero. All three
results are valid indices for the original nonempty input alphabet. -/
namespace RegScript.FourHNative

private theorem distributed (widths : Array Nat) (s n : Nat) (p : Packed)
    (room : s+n ≤ widths.size) (previous : ∀ i, p.data i < widths.size) :
    ∀ i, (distribute widths s p n).data i < widths.size := by
  induction n generalizing s p with
  | zero => exact previous
  | succ n ih =>
    unfold distribute
    apply ih _ _ (by omega)
    intro i
    by_cases zero : widths[s]! = 0
    · simp [zero, previous]
    · simp [zero, Packed.insert]
      split <;> first | omega | exact previous _

private theorem packed_bounds (widths : Array Nat) (limit : Nat) (f : FlatCode)
    (nonempty : 0 < widths.size) (ok : packWidths widths limit = some f) :
    ∀ i, f.symbols i < widths.size := by
  unfold packWidths at ok
  cases h : histogram widths limit (fun _ => 0) 0 widths.size with
  | none => simp [h] at ok
  | some counts =>
    simp only [h, bind, Option.bind_some, pure, Option.some.injEq] at ok
    subst f
    exact distributed widths 0 widths.size _ (by simp) (fun _ => nonempty)

/-- The value path of Code::read when its bit source may have already
underrun. Returning an arbitrary Nat at each get overapproximates all
sticky-error and repeated zero-extended reads. The loop still stops at
its first match and returns zero on exhaustion. -/
private def rawWalk (f : FlatCode) (get : Nat → Nat) (w prefixVal first index : Nat) :
    Nat → Nat
  | 0 => 0
  | n+1 =>
    let p := 2*prefixVal + get w
    if p < first+f.count w then f.symbols (index+p-first)
    else rawWalk f get (w+1) p (2*(first+f.count w)) (index+f.count w) n

def rawSymbol (code : NativeCode) (look : Nat) (get : Nat → Nat) : Nat :=
  match code.quick look with
  | some entry => entry.symbol
  | none => rawWalk code.flat get 1 0 0 0 compiledFormat.maxWidth

private theorem walk_bound (f : FlatCode) (get : Nat → Nat) (w p first off n size : Nat)
    (positive : 0 < size) (symbols : ∀ i, f.symbols i < size) :
    rawWalk f get w p first off n < size := by
  induction n generalizing w p first off with
  | zero => exact positive
  | succ n ih => rw [rawWalk]; split; exact symbols _; exact ih _ _ _ _

private theorem rawSymbol_bound {widths : Array Nat} {n : Nat} {code : NativeCode}
    (nonempty : 0 < widths.size) (ok : buildCode widths n = some code)
    (sound : QuickSound code.flat 15 code.quick) (look : Nat) (get : Nat → Nat) :
    rawSymbol code look get < widths.size := by
  unfold buildCode at ok
  cases built : packWidths widths n with
  | none => simp [built] at ok
  | some flat =>
    cases laid : codeLayout (sizesAt flat.count 1 compiledFormat.maxWidth) with
    | none => simp [built,laid] at ok
    | some pairs =>
      simp [built,laid] at ok
      subst code
      have bounded := packed_bounds _ n flat nonempty built
      change (match fillQuick flat pairs look with
        | some e => e.symbol | none => rawWalk flat get 1 0 0 0 compiledFormat.maxWidth) < widths.size
      cases hit : (fillQuick flat pairs) look with
      | none => exact walk_bound flat get 1 0 0 0 15 _ nonempty bounded
      | some e =>
        have entry := (sound _ _ hit).2.2.2.2
        change e.symbol < widths.size
        rw [entry]
        exact bounded _

theorem rawSymbol_lt {widths : Array Nat} {n : Nat} {code : NativeCode}
    (nonempty : 0 < widths.size) (limit : n = 7 ∨ n = 15) (size : widths.size ≤ 400)
    (bounded : ∀ x ∈ widths, x ≤ n) (built : buildCode widths n = some code)
    (look : Nat) (get : Nat → Nat) : rawSymbol code look get < widths.size := by
  have related := buildCode_eq widths n limit size bounded
  rw [built] at related
  cases h : FourHWire.codeTable widths n with
  | none => rw [h] at related; cases related
  | some wire =>
    rw [h] at related
    exact rawSymbol_bound nonempty built (Option.rel_some_some.mp related).2.2.2.2 look get

/-- Both unguarded C++ array subscripts are in range for every possible
input to an admitted codebook, even when Bits.valid became false during
the failing token and zero extension selected a symbol anyway. -/
theorem token_indices {c c' : FourHWire.Cursor} {l d : NativeCode}
    (ready : tablesFrom buildCode NativeCode.read c = some ((l,d),c')) (key : Nat)
    (get : Nat → Nat) :
    let symbol := rawSymbol l key get
    symbol < 400 ∧ (symbol-256)/36 < 4 ∧ rawSymbol d key get < 37 := by
  obtain ⟨⟨lw,ls,lb,lc⟩,⟨dw,ds,db,dc⟩⟩ := table_origins ready
  have lit := rawSymbol_lt (by omega : 0 < lw.size) (Or.inr rfl) (by omega) lb lc key get
  have dist := rawSymbol_lt (by omega : 0 < dw.size) (Or.inr rfl) (by omega) db dc key get
  dsimp only
  omega

end RegScript.FourHNative

