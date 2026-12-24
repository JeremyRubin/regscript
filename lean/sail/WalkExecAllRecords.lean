import WalkExecAllHandlers
import RegScript.ReleaseControl.Admission

/-! Recover each routine ID and argument span from an arbitrary scanned
  batch. The terminator belongs to the batch, even for a final nullary call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

variable {dir : ReleaseControl.Directory} {pos loops fuel fee : Nat} {id arity b kind : UInt8}
  {tail next rest bs program : Bytes} {args : List Arg} {more : List Call}
  {atom : ReleaseControl.Atom} {defs : List Routine}

/-- The IDs are resolved against the same directory at every iteration. -/
inductive Records (dir : ReleaseControl.Directory) : Bytes → List Call → Bytes → Prop where
  | stop {rest : Bytes} : Records dir (255::rest) [] rest
  | call {id arity : UInt8} {args : List Arg} {bs next rest : Bytes} {more : List Call} :
    id ≠ 255 →
    (arities dir)[id.toNat]? = some arity →
    readArgs dir.cursorBanks.length arity.toNat bs = some (args,next) →
    Records dir next more rest →
    Records dir (id::bs) (⟨id.toNat,args⟩::more) rest

theorem Records.ofRead
    (read : records (arities dir) dir.cursorBanks.length (callMarker dir none)
      fuel tail = some (.parsed more rest)) : Records dir tail more rest := by
  induction fuel generalizing tail more with
  | zero => cases tail <;> contradiction
  | succ fuel ih =>
    cases tail with
    | nil => contradiction
    | cons id bs =>
      rw [records] at read
      split at read
      · rename_i last
        subst id
        cases read
        exact .stop
      rename_i valid
      simp only [ReleaseBatch.record, bind, Option.bind_eq_some_iff,
        Prod.exists, pure, Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨_, _, ⟨arity, inputs, args, next, parsed, rfl, rfl⟩, read⟩ := read
      simp only [callMarker, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at read
      obtain ⟨result, suffix, done⟩ := read
      cases result with
      | marker => cases done
      | parsed calls bytes =>
        cases done
        exact .call valid inputs parsed (ih suffix)

theorem Records.batch {batch : ReleaseBatch.Batch}
    (read : ReleaseBatch.read (arities dir) dir.cursorBanks (callMarker dir none) tail =
      some (.parsed batch rest)) :
    ∃ (id arity : UInt8), ∃ bs args next more, tail = id::bs ∧
      batch = ⟨dir.cursorBanks, arities dir, ⟨id.toNat,args⟩::more⟩ ∧
      (arities dir)[id.toNat]? = some arity ∧
      readArgs dir.cursorBanks.length arity.toNat bs = some (args,next) ∧
      Records dir next more rest := by
  obtain ⟨as, banks, nonempty, wire⟩ := read_records read
  cases batch with
  | mk banks' arities' calls =>
    dsimp only at as banks nonempty wire
    subst banks' arities'
    cases ofRead wire with
    | stop => contradiction
    | call valid inputs parsed later =>
      exact ⟨_, _, _, _, _, _, rfl, rfl, inputs, parsed, later⟩

/-- Only RESTORE uses the caller's return mask. For BATCH the remaining
    records start at the first byte after the current argument list. -/
inductive AfterRecord (dir : ReleaseControl.Directory) (id : UInt8) (args : List Arg)
    (next : Bytes) : UInt8 → ReleaseControl.Atom → Bytes → Prop where
  | direct : AfterRecord dir id args next 0x5c
      (.call ⟨⟨id.toNat,args⟩, dir.cursorBanks, none⟩) next
  | restore {mask} : dir.returns[id.toNat]? = some mask →
    AfterRecord dir id args next 0x5e
      (.call ⟨⟨id.toNat,args⟩, dir.cursorBanks, some mask⟩) next
  | batch {more : List Call} {rest : Bytes} : Records dir next more rest →
    AfterRecord dir id args next 0x5d
      (.batch ⟨dir.cursorBanks, arities dir, ⟨id.toNat,args⟩::more⟩) rest

theorem AfterRecord.header (after : AfterRecord dir id args next b atom rest) : IsCall b := by
  cases after <;> simp [IsCall]

theorem AfterRecord.reject {effects : ReleaseControl.Effects State} {k : Scope} {st : State}
    (after : AfterRecord dir id args next b atom rest) (meter : UnitDispatch effects)
    (failed : invokeRecord (callEffects effects (ReleaseControl.invoke effects defs) k.ids k.ifs)
      dir.cursorBanks b id args st = none) :
    runAtom effects (ReleaseControl.invoke effects defs) k.ids k.ifs pos st atom = none := by
  cases after with
  | direct | restore =>
    simp only [invokeRecord, recordArgs, recordState, show (0x5c : UInt8) ≠ 0x5d by decide,
      show (0x5e : UInt8) ≠ 0x5d by decide, false_and, ↓reduceIte, callEffects] at failed
    simp only [runAtom, runDirect, bind, callEffects, ← Option.bind_assoc, failed, Option.bind_none]
  | batch =>
    have paid := meter st
    simp only [invokeRecord, recordArgs, recordState, true_and, ↓reduceIte, callEffects] at failed
    simp only [runAtom, ReleaseBatch.execute, visit, ReleaseBatch.invoke, bind, callEffects]
    cases debit : effects.debit 1 st with
    | none => rfl
    | some charged =>
      rw [debit, Option.map_some] at paid
      split at paid
      · contradiction
      rename_i room
      rw [if_neg room] at failed
      simp only [Option.bind_some, Option.some.inj paid, failed, Option.bind_none]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
