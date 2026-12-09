import RegScript.NativeLexicalDepth
import RegScript.NativeLayout

namespace RegScript.Native.Layout
open Wire

/-- Each saved repeat length belongs to the same physical scan frame. IF
retains the depth of the false arm until that arm has been scanned. -/
inductive SavedScopes (wire : Bytes) : Nat → List Scan.Saved → List (Repeat α) → Prop where
  | nil {hi} : SavedScopes wire hi [] []
  | branch {hi stop parent fs rs} :
      AtDepth wire (Scan.loops fs) hi stop →
      AtDepth wire (Scan.loops fs) stop parent → SavedScopes wire parent fs rs →
      SavedScopes wire hi (⟨false,stop,parent⟩ :: fs) rs
  | loop {stop parent fs rs} (r : Repeat α) :
      AtDepth wire (Scan.loops fs + 1) (stop - r.length) stop →
      AtDepth wire (Scan.loops fs) stop parent → SavedScopes wire parent fs rs →
      SavedScopes wire stop (⟨true,stop,parent⟩ :: fs) (r :: rs)

structure Scopes (wire : Bytes) (s : Scan.State) (log : Log α) : Prop where
  current : AtDepth wire (Scan.loops s.frames) s.pc s.limit
  saved : SavedScopes wire s.limit s.frames log.repeats

theorem Scopes.start (wire : Bytes) (c : Counters α) :
    Scopes wire (Scan.initial wire) ⟨c,[]⟩ := ⟨.root wire, .nil⟩

theorem Scopes.next [Add α] [Sub α] [Mul α] [OfNat α 1] [NatCast α]
    {wire : Bytes} {s t : Scan.State} {log : Log α} (ok : Scopes wire s log)
    (target : Nat) (ord : Nat → Nat) (step : Scan.step wire s = .inr t) :
    Scopes wire t (observe wire target ord s log) := by
  obtain ⟨pc,hi,fs⟩ := s
  obtain ⟨counts, reps⟩ := log
  obtain ⟨depth, saved⟩ := ok
  dsimp only at depth saved ⊢
  unfold Scan.step at step
  unfold observe
  dsimp only at step ⊢
  by_cases endOfRange : pc = hi
  · subst pc
    rw [if_pos rfl] at step ⊢
    cases saved with
    | nil => contradiction
    | @branch hi stop parent fs rs no rest outer =>
      by_cases further : hi < stop
      · simp [further] at step
        subst t
        cases reps <;> refine ⟨by simpa [Scan.loops] using no, .branch ?_ rest outer⟩ <;>
          intro x low upper <;> dsimp only at low upper <;> omega
      · simp [further] at step
        subst t
        cases reps <;> exact ⟨rest, outer⟩
    | loop r inner rest outer =>
      simp at step
      subst t
      exact ⟨rest,outer⟩
  · rw [if_neg endOfRange] at step ⊢
    cases bytes : rangeBytes wire pc hi with
    | nil => simp [bytes] at step
    | cons h tail =>
      rw [bytes] at step
      simp only [CHeader.fromAction_eq] at step ⊢
      cases parsed : frame h tail with
      | none => simp [parsed] at step
      | some fr =>
        rw [parsed] at step
        cases fr with
        | success => contradiction
        | op args rest =>
          cases step
          exact ⟨depth.op bytes parsed,saved⟩
        | branch sel width yes no rest =>
          dsimp only at step
          split at step <;> try contradiction
          cases step
          obtain ⟨left, right, exit⟩ := depth.branch bytes parsed
          exact ⟨by simpa [Scan.loops] using left, .branch right exit saved⟩
        | loop n body rest =>
          dsimp only at step
          split at step <;> try contradiction
          cases step
          obtain ⟨enter, exit⟩ := depth.loop bytes parsed
          refine ⟨by simpa [Scan.loops] using enter, .loop _ ?_ exit saved⟩
          simpa using enter

end RegScript.Native.Layout
