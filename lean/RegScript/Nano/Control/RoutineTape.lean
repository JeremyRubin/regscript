import RegScript.Nano.Program.Tokens

namespace RegScript.NanoBase.RoutineTape
open ReleaseControl ProgramTokens

/-- After directory admission every instruction in a definition has the
same frame in main mode at every inherited loop depth. CALL and BATCH
cannot supply a successful definition-mode frame. -/
private theorem allowed (d : Directory) (inner outer : Nat) (h : UInt8) (bs : Bytes) (t : ReleaseControl.Frame)
    (ok : ReleaseControl.frame d true inner h bs=some t) : ReleaseControl.frame d false outer h bs=some t := by
  by_cases call : h = 0x5c
  · simp [ReleaseControl.frame,call,guard,failure] at ok
  by_cases batch : h = 0x5d
  · simp [ReleaseControl.frame,batch,guard,failure] at ok
  simpa only [ReleaseControl.frame,call,batch,if_false] using ok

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
