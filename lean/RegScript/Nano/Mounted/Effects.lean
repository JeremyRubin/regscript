import RegScript.Nano.Mounted.Trace

namespace RegScript.NanoBase.MountedTrace
open ReleaseControl CandidateProbe ProgramTokens TapeWalk TapeRefinement ControlBranch MountedScan PresentedExecution

abbrev reader (i : Input s extra) := ProgramTokens.source i.directory false (registers s i.admission).bytes.toList

/-- The machine operations of an already scanned and charged instruction. -/
structure Operations (i : Input s extra) (a : Arms (M s extra)) (defs : Bool) (origin : Nat)
    (call : Call (M s extra)) (e : Effects ReleaseMachine.State) (invoke : Invoke ReleaseMachine.State) : Prop where
  atom : ∀ refs os f st, holds i refs os f st → ∀ pc len w op ifs,
    refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit →
    origin≤pc → (defs=false → Ordered (ports s extra) refs) → AtomPath.Located i.directory defs origin os pc op →
    Positioned (ports s extra) origin pc len os f → reader i pc len refs.length=.atom w op →
    Option.Rel (holds i refs os) (eval (TapeWalk.atom (ports s extra) a defs call pc w refs ifs) f)
      (runAtom e invoke os ifs pc st op)
structure Steps (i : Input s extra) (a : Arms (M s extra)) (defs : Bool) (origin : Nat)
    (call : Call (M s extra)) (e : Effects ReleaseMachine.State) (invoke : Invoke ReleaseMachine.State) : Prop extends Operations i a defs origin call e invoke where
  condition : ∀ refs os f st, holds i refs os f st → ∀ pc len c h y z,
    Positioned (ports s extra) origin pc len os f → reader i pc len refs.length=.branch c h y z →
    Option.Rel (fun g (v : Bool × ReleaseMachine.State) => holds i refs os g v.2 ∧ g (ports s extra).condition=v.1)
      (run (a.loadCondition (pc+1)) f) (do let (value,t) ← e.source os c st;return (← ValueTest.choose c value,t))
  dispatch : ∀ refs os f st, holds i refs os f st → ∀ pc len, Positioned (ports s extra) origin pc len os f →
    Option.Rel (fun g t => holds i refs os g t ∧ Positioned (ports s extra) origin pc len os g)
      (eval a.dispatch f) ((e.debit 1 st).map e.dispatch)
  debit : ∀ refs os f st, holds i refs os f st → ∀ pc len last w, reader i pc len refs.length=.loop last w →
    Option.Rel (holds i refs os) (eval (a.repeatDebit ((w+7)/8)) f) (e.debit ((w+7)/8) st)

/-- Program bytes, the scanner record, REPEAT counts and storage for live
loop ordinals all come from the same physical frame as the operands. -/
theorem assemble (i : Input s extra) (a : Arms (M s extra)) (defs : Bool) (origin : Nat)
    (call : Call (M s extra)) (e : Effects ReleaseMachine.State) (invoke : Invoke ReleaseMachine.State)
    (ordinary : ProgramFrame.accepted (ReleaseControl.scan i.directory false i.directory.main)=some false)
    (steps : Steps i a defs origin call e invoke) :
    EffectsAt (ports s extra) a defs false (reader i) origin call e invoke (holds i) (AtomPath.Located i.directory defs origin) where
  safe pc len depth := source_fits i.directory false _ pc len depth
  loaded refs os f st h := by
    obtain ⟨early,hit,rec⟩ := h.1.record
    have isFalse := Option.some.inj (hit.symm.trans ordinary)
    exact TapeBytes.loaded s 64 RawSpend.cells (workspace extra) f i.admission i.directory (isFalse ▸ rec) defs
  length _ _ _ _ h := h.2.1.length
  seek refs os f st h pc len := seek i refs os f st h origin pc len
  dispatch := steps.dispatch
  debit := steps.debit
  atom := steps.atom
  condition := steps.condition
  count refs os f st h pc len last w tok := by
    obtain ⟨_,_,rec⟩ := h.1.record
    exact TapeBytes.count s 64 RawSpend.cells (workspace extra) f i.admission i.directory rec.2 false pc len refs.length last w tok
  keep refs os f st room v h := writeLoop i refs os f st room v h
  enter refs os f st room k valid h := ⟨h.1.1,CursorState.Bindings.enter (MountedCursor.loops s 64 RawSpend.cells (workspace extra)) h.1.2.1 room k valid h.2,h.1.2.2.push _⟩
  leave _ _ _ _ _ _ h := ⟨⟨h.1,h.2.1.leave.1,h.2.2.pop⟩,h.2.1.leave.2⟩

end RegScript.NanoBase.MountedTrace
