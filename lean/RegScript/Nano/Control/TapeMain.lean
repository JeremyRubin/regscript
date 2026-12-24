import RegScript.Nano.Control.TapeInvocation

namespace RegScript.NanoBase.TapeMain
open ReleaseControl ProgramTokens ControlBranch TapeWalk TapeRefinement TapeInvocation

/-- A scanner marker exits with the exact incoming state even if the
ordinary stream contains unread bytes or the entry budget is empty. -/
theorem marker (p : Pins n m) (a : Arms m) (start len : Fin 32 → Fin m) (f : Frame m)
    (early : f (p.main.pin (ProgramFrame.stopPin n))=true) :
    run (TapeWalk.body p a start len) f=some f := by
  simp only [TapeWalk.body_eq,plan,eval,early,if_true,skip,run]

private def finishFrame (p : Pins n m) : Plan m :=
  .word p.streamPosition.pin p.streamLength fun pos => if pos=p.streamLength then skip else reject

private theorem exhausted (p : Pins n m) (f : Frame m) :
    eval (finishFrame p) f = if readWord f p.streamPosition.pin=p.streamLength then some f else none := by
  change (if readWord f p.streamPosition.pin≤p.streamLength then
    eval (if readWord f p.streamPosition.pin=p.streamLength then skip else reject) f else none)=_
  by_cases same : readWord f p.streamPosition.pin=p.streamLength
  · simp [same,skip,eval,run]
  · by_cases below : readWord f p.streamPosition.pin≤p.streamLength <;> simp [same,below,reject,eval,run]

/-- Ordinary termination requires the exact stream end on the physical
cursor. A matched release execution can reject in any opcode or leave
unread bytes, including when no opcodes were executed. -/
theorem regular (d : Directory) (program : Bytes) (p : Pins n m) (a : Arms m)
    (e : Effects σ) (defs : List Routine) (rel : Relation m σ) (finish : σ → Bool)
    (startPin sizePin : Fin 32 → Fin m) (pc len : Nat) (code : List Instr) (f : Frame m) (s : σ)
    (rep : rel [] [] f s) (notMarked : f (p.main.pin (ProgramFrame.stopPin n))=false)
    (start : readWord f startPin=pc) (size : readWord f sizePin=len) (inside : pc+len≤program.length) (physical : pc+len≤n)
    (count : readWord f p.routineCount=defs.length) (small : defs.length≤255)
    (admitted : ProgramTokens.range (source d none program) false len pc len ⟨0,0⟩ []=.code code)
    (checks : ∀ f s, rel [] [] f s → (readWord f p.streamPosition.pin=p.streamLength ↔ finish s=true))
    (effects : EffectsAt p a false false (source d none program) pc (TapeWalk.invoke p a defs.length)
      (relative pc e) (ReleaseControl.invoke e defs) rel allow)
    (scope : AtomPath.Covers allow [] code) :
    Option.Rel (rel [] []) (run (TapeWalk.body p a startPin sizePin) f)
      (do
        let .code main := ReleaseControl.scan d none ((program.drop pc).take len) | none
        let t ← execList e (ReleaseControl.invoke e defs) [] 0 s main
        guard (finish t)
        return t) := by
  have raw := admitted
  erw [ProgramTokens.window_eq d none program pc len inside] at raw
  have scanned := ScanOffsets.window_eq d none program pc len inside
  rw [raw] at scanned
  simp only [ScanOffsets.parsed,Scanner.frame_eq] at scanned
  rw [TapeWalk.body_eq,TapeWalk.plan,eval,notMarked,if_neg Bool.false_ne_true,
    selectWord _ _ _ _ _ start (by omega),selectWord _ _ _ _ _ size (by omega),selectWord _ _ _ _ _ count small,eval,←scanned]
  have ran := TapeRefinement.release _ _ _ _ _ _ _ _ _ _ effects len pc len [] [] 0 f s physical
    (Nat.zero_le _) (Nat.zero_le _) rep code admitted (Nat.le_refl _) (by intro _ j h;cases h) scope
  rw [correct,codeOffset] at ran
  apply LoopOrdinal.bind ran
  intro g t h
  change Option.Rel _ (eval (finishFrame p) g) _
  rw [exhausted]
  by_cases done_ : finish t
  · rw [if_pos ((checks g t h).mpr done_)]
    simpa [done_,guard] using (Option.Rel.some h)
  · rw [if_neg (mt (checks g t h).mp done_)]
    simp [done_,guard,failure]

end RegScript.NanoBase.TapeMain
