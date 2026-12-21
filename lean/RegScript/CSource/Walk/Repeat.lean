import RegScript.CSource.Walk.Repeat.IR
import RegScript.CSource.Walk.Code
import RegScript.CWalkResume

namespace RegScript.CSource.Repeat
open Native.Execute.FrameEnd
open RestrictedC.Verifier.Walk (nextRepeat importedNextRepeat next_repeat_source)

private theorem selected : Dispatch.lookup "next_repeat" = Clang.read importedNextRepeat := by
  apply ((Dispatch.generator_iff (Walk.generated nextRepeat ⟨8,by decide⟩ rfl) _).mpr _).symm
  rw [next_repeat_source]
  cases Clang.Release.layout.val <;> rfl

/-- Resolve the helper through the same table as its caller. A missing
body or unsupported operation cannot return a loop decision. -/
def call (p : Locations) (h : Heap) :=
  (Dispatch.lookup "next_repeat").bind (IR.run p h)

theorem call_eq (p : Locations) (h : Heap) :
    call p h = IR.run p h nextRepeat := by
  rw [call, selected, IR.round_trip]

private def continuedState (p : Locations) (heap : Heap) (f : FrameWords)
    (rest : List Native.Execute.Saved) (ids : Bytes) : Option Native.Execute.State := do
  let .half visits ← heap (p.addr .visits) | none
  let .byte i ← heap (p.addr .ordinal) | none
  let .size pc ← heap (p.addr .cursor) | none
  return ⟨pc.toNat, f.resume.toNat, {f with visits}.view :: rest, (i :: ids.tail).map UInt8.toNat⟩

/-- On another loop iteration, projecting the production helper's resulting
frame, cursor and ordinal slot from memory gives the exact next walker step.
The caller has already bounded the repeat length against its end offset. -/
theorem revisit_executionStep (ctx : VM.Context) (wire : Bytes) (st : VM.Machine)
    (p : Locations) (heap : Heap) (f : FrameWords) (rest : List Native.Execute.Saved)
    (ids : Bytes) (endPos : UInt64)
    (count : heap (p.addr .visits) = some (.half f.visits))
    (slot : heap (p.addr .ordinal) = some (.byte (ids.headD 0)))
    (len : heap (p.addr .length) = some (.byte f.len))
    (stop : heap (p.addr .stop) = some (.word f.resume))
    (revisit : 1 < f.visits.toNat) (fits : f.len.toUInt32 ≤ f.resume) :
    (do let (more, out) ← call p heap
        guard more
        let next ← continuedState p out f rest ids
        return Sum.inr (next, st)) =
      Native.Execute.executionStep ctx wire
        (⟨endPos.toNat, endPos.toNat, f.view :: rest, ids.map UInt8.toNat⟩, st) := by
  have again' : again f.visits = true := by simpa [again, UInt16.lt_iff_toNat_lt] using revisit
  rw [call_eq, IR.revisit _ _ _ _ _ _ count revisit slot len stop,
    executionStep_resume ctx wire endPos.toNat st f rest ids (fun _ => fits) (by omega)]
  have pos : nextPC f.resume f.len f.visits = f.resume - f.len.toUInt32 := by simp [nextPC, again']
  simp [again', guard, continuedState, put, p.disjoint.eq_iff, nextState, ← pos, nextLimit, machineOrdinal]

end RegScript.CSource.Repeat
