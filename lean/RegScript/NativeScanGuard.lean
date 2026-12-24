import RegScript.NativeScanGrammar

namespace RegScript.Native.Scan.Grammar

theorem complete_iff (g : Grammar) (wire : Bytes) (s : State) :
    g.step wire s = .inl .complete ↔ s.pc = s.limit ∧ s.frames.isEmpty := by
  by_cases e : s.pc = s.limit
  · cases fs : s.frames with
    | nil => simp [Scan.Grammar.step, e, fs]
    | cons f rest =>
      simp only [Scan.Grammar.step, e, if_true, fs, List.isEmpty_cons, Bool.false_eq_true,
        and_false, iff_false]
      split <;> simp
  · simp only [Scan.Grammar.step, e, if_false, false_and, iff_false]
    cases bs : rangeBytes wire s.pc s.limit with
    | nil => simp
    | cons h tail =>
      dsimp only
      cases raw : g.read (Scan.loops s.frames) h tail with
      | none => simp
      | some f =>
        cases f <;> dsimp only <;> (try split) <;> simp

end RegScript.Native.Scan.Grammar
