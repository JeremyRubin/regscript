import RegScript.Nano.FourH.Reader

namespace RegScript.NanoBase.Auth.Stream
open FourHWire (Code Cursor)

private def Below (rows : Code) (bound : Nat) :=
  ∀ (i : Fin rows.size) v, v ∈ rows[i.val]! → v < bound

private theorem push_below {rows : Code} (small : Below rows bound) (w v : Nat) (vfit : v < bound) :
    Below (rows.modify w (·.push v)) bound := by
  intro i x member
  have fit : i.val < rows.size := by simpa using i.isLt
  have h := small ⟨i.val,fit⟩ x
  by_cases eq : w = i.val
  · simp [fit,Array.getElem_modify,eq] at member h
    rcases member with old | rfl
    · exact h old
    · exact vfit
  · simp [fit,Array.getElem_modify,eq] at member h
    exact h member

private theorem group_below (widths : Array Nat) (lim pos left : Nat) (rows final : Code)
    (ok : FourHWire.groupRows widths lim rows pos left = some final) (room : pos+left ≤ widths.size)
    (small : Below rows widths.size) : Below final widths.size := by
  induction left generalizing pos rows with
  | zero => cases ok; exact small
  | succ left ih =>
    let w := widths[pos]!
    by_cases valid : w ≤ lim
    · by_cases zero : w = 0
      · apply ih (pos+1) rows _ (by omega) small
        simpa [FourHWire.groupRows,show widths[pos]! ≤ lim from valid,show widths[pos]! = 0 from zero,guard] using ok
      · apply ih (pos+1) (rows.modify w (·.push pos)) _ (by omega) (push_below small w pos (by omega))
        simpa [FourHWire.groupRows,show widths[pos]! ≤ lim from valid,show widths[pos]! ≠ 0 from zero,guard,w] using ok
    · simp [FourHWire.groupRows,show ¬widths[pos]! ≤ lim from valid,guard,failure] at ok

private theorem table_below (widths : Array Nat) (lim : Nat) (g : Code) (ok : FourHWire.codeTable widths lim = some g) :
    Below g widths.size := by
  cases h : FourHWire.byWidth widths lim with
  | none => simp [FourHWire.codeTable,h] at ok
  | some a =>
    simp only [FourHWire.codeTable,h,bind,Option.bind_some] at ok
    split at ok
    · cases ok
      apply group_below widths lim 0 widths.size _ _ h (by omega)
      intro i v h
      have fit : i.val < lim+1 := by simpa using i.isLt
      simp [fit] at h
    · cases ok

private theorem walk_below (rows : Code) (bound : Nat) (small : Below rows bound)
    (left w p first : Nat) (cur after : Cursor) (s : Nat) (depth : w+left ≤ rows.size)
    (reach : first ≤ 2*p) (got : FourHWire.walkSymbol rows w p first left cur = some (s,after)) : s < bound := by
  induction left generalizing cur w p first with
  | zero => cases got
  | succ left ih =>
    cases cur with
    | mk bs pos =>
      simp only [FourHWire.walkSymbol,bind,StateT.bind,Symbol.oneBit] at got
      split at got <;> simp only [Option.bind_some,Option.bind_none] at got
      · let q := 2*p+(Symbol.bitAt bs pos).toNat
        change (if q < first+rows[w]!.size then pure (rows[w]![q-first]!) else
          FourHWire.walkSymbol rows (w+1) q (2*(first+rows[w]!.size)) left) ⟨bs,pos+1⟩ = some (s,after) at got
        split at got
        · rename_i hit
          cases got
          have low : first ≤ q := by dsimp [q]; omega
          have jfit : q-first < rows[w]!.size := by omega
          apply small ⟨w,by omega⟩
          simp [jfit]
        · apply ih _ _ _ _ (by omega) (by omega) got
      · cases got

theorem boundedSymbol_eq (widths : Array Nat) (lim : Nat) (rows : Code) (built : FourHWire.codeTable widths lim = some rows)
    (shape : rows.size = lim+1) : boundedSymbol rows widths.size = FourHWire.symbol rows := by
  funext cur
  change (FourHWire.symbol rows cur).bind (fun (v,c) => ((if v < widths.size then pure v else failure) : FourHWire.Read Nat) c) = _
  cases h : FourHWire.symbol rows cur with
  | none => rfl
  | some x =>
    obtain ⟨v,c⟩ := x
    have below := walk_below rows widths.size (table_below widths lim rows built) (rows.size-1) 1 0 0 cur c v (by omega) (by decide) h
    simp only [Option.bind_some,if_pos below]
    rfl

end RegScript.NanoBase.Auth.Stream
