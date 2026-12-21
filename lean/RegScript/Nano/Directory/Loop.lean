import RegScript.Nano.Directory.Bounds
import RegScript.Nano.Directory.State

namespace RegScript.NanoBase.DirectoryMachine

private theorem indices (n : Nat) : (List.finRange n).map Fin.val = List.range' 0 n := by
  apply List.ext_getElem
  · simp
  · intro j h _; simp

/-- Execute the active prefix of a statically bounded table. Each active
entry preserves its count word; inactive slots never read their data. -/
private theorem active (word : σ → Nat) (step : Nat → σ → Option σ)
    (keeps : ∀ i s t, step i s = some t → word t = word s)
    (first limit : Nat) (st : σ) (fit : word st ≤ first+limit) :
    (List.range' first limit).foldlM
      (fun s i => if i<word s then step i s else some s) st =
    (List.range' first (word st-first)).foldlM (fun s i => step i s) st := by
  induction limit generalizing first st with
  | zero =>
    have same : word st-first=0 := by omega
    simp [same]
  | succ k ih =>
    rw [List.range'_succ,List.foldlM_cons]
    by_cases has : first<word st
    · have split : word st-first = (word st-(first+1))+1 := by omega
      rw [if_pos has,split,List.range'_succ,List.foldlM_cons]
      cases row : step first st with
      | none => rfl
      | some s =>
        have same := keeps first st s row
        have next := ih (first+1) s (by omega)
        simpa only [Option.bind_some,bind,same] using next
    · have now : word st-first=0 := by omega
      have later : word st-(first+1)=0 := by omega
      rw [if_neg has,now]
      simpa only [List.range'_zero,List.foldlM_nil,bind,Option.bind_some,later] using ih (first+1) st (by omega)

theorem counted_prefix (cap limit : Nat) (r : Row) (step : Nat → DirectoryFile.State cap rows →
    Option (DirectoryFile.State cap rows))
    (keeps : ∀ i s t, step i s=some t → t.word r=s.word r) (st : DirectoryFile.State cap rows) :
    counted r limit (fun i => step i.val) st =
      if limit < (st.word r).toNat then none else
        (List.range' 0 (st.word r).toNat).foldlM (fun s i => step i s) st := by
  unfold counted
  split
  · rfl
  · rename_i fit
    let count (s : DirectoryFile.State cap rows) := (s.word r).toNat
    have stable (i : Nat) (s t : DirectoryFile.State cap rows) (ok : step i s=some t) : count t=count s :=
      congrArg BitVec.toNat (keeps i s t ok)
    have converted := active count step stable 0 limit st (by dsimp [count]; omega)
    rw [←indices,List.foldlM_map] at converted
    simpa only [count,Nat.sub_zero] using converted

end RegScript.NanoBase.DirectoryMachine
