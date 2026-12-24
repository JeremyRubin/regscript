import RegScript.Nano.Program.Tokens

namespace RegScript.NanoBase.RoutineTape
open ReleaseControl ProgramTokens ReleaseBatch

/-- Every record consumed in an admitted batch was a descending edge.
Removing the marker test therefore preserves its exact endpoint. -/
private theorem records_eq {as : Bytes} {count : Nat} {marker : Nat → Bool}
    {fuel : Nat} {wire rest : Bytes} {calls : List Call}
    (ok : records as count marker fuel wire = some (.parsed calls rest)) :
    records as count (fun _ => false) fuel wire = some (.parsed calls rest) := by
  induction fuel generalizing wire calls with
  | zero => cases wire <;> contradiction
  | succ fuel ih =>
    cases wire with
    | nil => contradiction
    | cons id bs =>
      rw [records] at ok ⊢
      split at ok
      · rename_i done; rw [if_pos done]; exact ok
      rename_i more
      simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ok
      obtain ⟨c,next,hit,tail⟩ := ok
      split at tail
      · cases tail
      obtain ⟨result,parsed,done⟩ := Option.bind_eq_some_iff.mp tail
      cases result with
      | marker => cases done
      | parsed cs suffix =>
        cases done
        rw [if_neg more,hit]
        simp only [bind,Option.bind_some,Bool.false_eq_true,if_false,ih parsed]
        rfl

private theorem batch_eq {as banks wire rest : Bytes} {b : Batch} {marker : Nat → Bool}
    (ok : ReleaseBatch.read as banks marker wire = some (.parsed b rest)) :
    ReleaseBatch.read as banks (fun _ => false) wire = some (.parsed b rest) := by
  obtain ⟨a,c,n,parsed⟩ := read_records ok
  rw [ReleaseBatch.read,records_eq parsed]
  cases b with
  | mk bs ars calls =>
    dsimp only at a c n ⊢
    subst bs ars
    cases calls with
    | nil => contradiction
    | cons => rfl

/-- Only non-marker instructions of admitted definitions need to be
shared. A forbidden RESTORE never produces such an instruction. -/
private theorem allowed (d : Directory) (base inner outer : Nat) (h : UInt8) (bs : Bytes)
    (t : ReleaseControl.Frame) (ok : ReleaseControl.frame d (some base) inner h bs=some t)
    (valid : t≠.ordinary .success) : ReleaseControl.frame d none outer h bs=some t := by
  unfold ReleaseControl.frame at ok ⊢
  by_cases call : h=92 ∨ h=94
  · rw [if_pos call] at ok ⊢
    rcases call with rfl|rfl
    · simp only [directFrame,guard,bind,pure,Bool.true_or,if_true,Option.bind_some,
        show ((92:UInt8)==94)=false by decide,Bool.not_false] at ok ⊢
      cases parsed : record (arities d) d.cursorBanks.length bs with
      | none => rw [parsed] at ok; exact ok
      | some pair =>
        obtain ⟨c,rest⟩ := pair
        rw [parsed] at ok
        by_cases inRange : c.id<d.routines.length
        · simp only [Option.bind_some,inRange,if_true] at ok ⊢
          split at ok
          · cases ok; contradiction
          exact ok
        · simp [inRange,failure] at ok
    · simp [directFrame,guard,failure] at ok
  rw [if_neg call] at ok ⊢
  by_cases batch : h=93
  · rw [if_pos batch,batchFrame] at ok ⊢
    obtain ⟨result,hit,done⟩ := Option.bind_eq_some_iff.mp ok
    cases result with
    | marker => cases done; contradiction
    | parsed b rest =>
      cases done
      have eq := batch_eq hit
      change ReleaseBatch.read _ _ (callMarker d none) _ = _ at eq
      rw [eq]
      rfl
  rw [if_neg batch] at ok ⊢
  exact ok

theorem token_eq (d : Directory) (bs : Bytes) (base pc len inner outer : Nat)
    (valid : source d (some base) bs pc len inner ≠ .invalid)
    (clear : source d (some base) bs pc len inner ≠ .marker) :
    source d none bs pc len outer = source d (some base) bs pc len inner := by
  simp only [source,CompiledScan.read_eq,Scanner.frame_eq] at valid clear ⊢
  cases segment : (bs.drop pc).take len with
  | nil => rfl
  | cons h tail =>
    simp only
    cases ok : ReleaseControl.frame d (some base) inner h tail with
    | none => simp [segment,ok,token] at valid
    | some t =>
      rw [allowed _ _ _ _ _ _ _ ok]
      intro hit; subst t; simp [segment,ok,token] at clear

end RegScript.NanoBase.RoutineTape
