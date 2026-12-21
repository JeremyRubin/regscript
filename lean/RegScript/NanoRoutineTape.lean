import RegScript.Nano.Program.Tokens

namespace RegScript.NanoBase.RoutineTape
open ReleaseControl ProgramTokens

/-- After directory admission every instruction in a definition has the
same frame in main mode at every inherited loop depth. CALL, BATCH and
SIGSITE cannot supply a successful definition-mode frame. -/
private theorem allowed (d : Directory) (inner outer : Nat) (h : UInt8) (bs : Bytes) (t : ReleaseControl.Frame)
    (ok : ReleaseControl.frame d true inner h bs=some t) : ReleaseControl.frame d false outer h bs=some t := by
  by_cases policy : h.toNat/16=11
  · cases bs with
    | nil => simp [ReleaseControl.frame,policy] at ok
    | cons k tail =>
      simp only [ReleaseControl.frame,policy,bne_self_eq_false,Bool.false_eq_true,if_false] at ok ⊢
      split at ok <;> rename_i invalid
      · simpa only [invalid,if_true] using ok
      rw [if_neg invalid]
      split at ok <;> rename_i batch
      · simp [guard,bind,failure] at ok
      rw [if_neg batch]
      split at ok <;> rename_i call
      · simp [guard,bind,failure] at ok
      rw [if_neg call]
      split at ok <;> rename_i bank
      · simpa [bank] using ok
      rw [if_neg bank]
      simpa only [Bool.true_and,decide_eq_true_eq] using
        (show _ from by split at ok <;> first | contradiction | exact ok)
  · simpa [ReleaseControl.frame,policy] using ok

theorem token_eq (d : Directory) (bs : Bytes) (pc len inner outer : Nat)
    (valid : source d true bs pc len inner ≠ .invalid) :
    source d false bs pc len outer = source d true bs pc len inner := by
  simp only [source,CompiledScan.read_eq,Scanner.frame_eq] at valid ⊢
  cases segment : (bs.drop pc).take len with
  | nil => rfl
  | cons h tail =>
    simp only
    cases ok : ReleaseControl.frame d true inner h tail with
    | none => simp [segment,ok,token] at valid
    | some t => rw [allowed _ _ _ _ _ _ ok]

end RegScript.NanoBase.RoutineTape
