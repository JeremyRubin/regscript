import WalkExecReplay
import RegScript.ReleasePartitions

/-! Split one ordinary event from replay independently of the opcode
  family. The handler receives the original offset and active ordinals.
  The suffix starts after the exact framed bytes and sees the full
  returned state. A failed debit or handler skips that suffix. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {dir : ReleaseControl.Directory} {definition : Option Nat}
  {d : ReleaseControl.Depth} {b kind : UInt8} {tail args rest : Bytes}
  {fuel pos ifs loops : Nat} {ids : List Nat}

theorem ordinarySuffix
    (read : Extensions.reader dir definition loops b tail = some (.ordinary (.op args rest)))
    (room : (b::tail).length ≤ fuel+1) : tail = args ++ rest ∧ rest.length ≤ fuel := by
  have split : tail = args ++ rest := Extensions.reader_parts _ _ _ _ _ _ read
  rw [split, List.length_cons, List.length_append] at room
  exact ⟨split, by omega⟩

theorem ordinaryRange {σ : Type} {e : ReleaseControl.Effects σ}
    {call : ReleaseControl.Invoke σ} {st : σ}
    (read : Extensions.reader dir definition d.loops b tail = some (.ordinary (.op args rest))) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      (ReleaseControl.execInstr e call ids ifs st (.atom pos (.ordinary b args))).bind
        (fun state => ReleaseReplay.range dir definition e call fuel (pos+1+args.length) d rest ids ifs state Extensions.reader) := by
  rw [ReleaseReplay.range, read, ReleaseControl.execInstr]
  simp only [ReleaseReplay.enter, ReleaseControl.runAtom, bind, pure, Option.bind_assoc,
    Option.bind_some]

variable {st next : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

theorem UnitDispatch.ordinaryRange (dispatch : UnitDispatch e)
    (read : Extensions.reader dir definition d.loops b tail = some (.ordinary (.op args rest))) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      if st.remaining = 0 then none else
        (e.ordinary ids pos b args (dispatchState st)).bind
          (fun state => ReleaseReplay.range dir definition e call fuel (pos+1+args.length) d rest ids ifs state Extensions.reader) := by
  have event : ReleaseControl.execInstr e call ids ifs st (.atom pos (.ordinary b args)) =
      ((e.debit 1 st).map e.dispatch).bind (e.ordinary ids pos b args) := by
    rw [ReleaseControl.execInstr, Option.map_eq_bind, Option.bind_assoc]
    rfl
  rw [Preflight.ordinaryRange read, event, dispatch]
  split <;> rfl

theorem UnitDispatch.ordinaryNext (dispatch : UnitDispatch e)
    (read : Extensions.reader dir definition d.loops b tail = some (.ordinary (.op args rest)))
    (paid : st.remaining ≠ 0) (ran : e.ordinary ids pos b args (dispatchState st) = some next) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      ReleaseReplay.range dir definition e call fuel (pos+1+args.length) d rest ids ifs next Extensions.reader := by
  rw [dispatch.ordinaryRange read, if_neg paid, ran, Option.bind_some]

theorem UnitDispatch.ordinaryReject (dispatch : UnitDispatch e)
    (read : Extensions.reader dir definition d.loops b tail = some (.ordinary (.op args rest)))
    (stop : st.remaining = 0 ∨ e.ordinary ids pos b args (dispatchState st) = none) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader = none := by
  rw [dispatch.ordinaryRange read]
  rcases stop with short | rejected
  · rw [if_pos short]
  rw [rejected, Option.bind_none, ite_self]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
