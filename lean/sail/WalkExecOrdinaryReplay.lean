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

/-- Non-marker policy instructions outside the bank range use the
    ordinary callback, including instructions with variable-size fields. -/
theorem packedOrdinaryFrame (family : b.toNat / 16 = 11)
    (live : ReleaseControl.policyMarker kind.toNat = false)
    (ordinary : ¬ (0x40 ≤ kind.toNat ∧ kind.toNat ≤ 0xa6))
    (parsed : ReleaseControl.policy b kind tail = some (.op args rest))
    (dir : ReleaseControl.Directory) (definition : Option Nat) (loops : Nat) :
    ReleaseControl.frame dir definition loops b (kind::tail) =
      some (.ordinary (.op args rest)) := by
  have ne (n : UInt8) (small : n.toNat < 176) : b ≠ n := by rintro rfl; omega
  simp [ReleaseControl.frame, family, ne 0x5c (by decide), ne 0x5e (by decide),
    ne 0x5d (by decide), ne 0x53 (by decide), live, ordinary, parsed]

theorem ordinarySuffix
    (read : ReleaseControl.frame dir definition loops b tail = some (.ordinary (.op args rest)))
    (room : (b::tail).length ≤ fuel+1) : tail = args ++ rest ∧ rest.length ≤ fuel := by
  have split : tail = args ++ rest := ReleaseControl.frame_parts _ _ _ _ _ _ read
  rw [split, List.length_cons, List.length_append] at room
  exact ⟨split, by omega⟩

theorem ordinaryRange {σ : Type} {e : ReleaseControl.Effects σ}
    {call : ReleaseControl.Invoke σ} {st : σ}
    (read : ReleaseControl.frame dir definition d.loops b tail = some (.ordinary (.op args rest))) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st =
      (ReleaseControl.execInstr e call ids ifs st (.atom pos (.ordinary b args))).bind
        (ReleaseReplay.range dir definition e call fuel (pos+1+args.length) d rest ids ifs) := by
  rw [ReleaseReplay.range, read, ReleaseControl.execInstr]
  simp only [ReleaseReplay.enter, ReleaseControl.runAtom, bind, pure, Option.bind_assoc,
    Option.bind_some]

variable {st next : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

theorem UnitDispatch.ordinaryRange (dispatch : UnitDispatch e)
    (read : ReleaseControl.frame dir definition d.loops b tail = some (.ordinary (.op args rest))) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st =
      if st.remaining = 0 then none else
        (e.ordinary ids pos b args (dispatchState st)).bind
          (ReleaseReplay.range dir definition e call fuel (pos+1+args.length) d rest ids ifs) := by
  have event : ReleaseControl.execInstr e call ids ifs st (.atom pos (.ordinary b args)) =
      ((e.debit 1 st).map e.dispatch).bind (e.ordinary ids pos b args) := by
    rw [ReleaseControl.execInstr, Option.map_eq_bind, Option.bind_assoc]
    rfl
  rw [Preflight.ordinaryRange read, event, dispatch]
  split <;> rfl

theorem UnitDispatch.ordinaryNext (dispatch : UnitDispatch e)
    (read : ReleaseControl.frame dir definition d.loops b tail = some (.ordinary (.op args rest)))
    (paid : st.remaining ≠ 0) (ran : e.ordinary ids pos b args (dispatchState st) = some next) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st =
      ReleaseReplay.range dir definition e call fuel (pos+1+args.length) d rest ids ifs next := by
  rw [dispatch.ordinaryRange read, if_neg paid, ran, Option.bind_some]

theorem UnitDispatch.ordinaryReject (dispatch : UnitDispatch e)
    (read : ReleaseControl.frame dir definition d.loops b tail = some (.ordinary (.op args rest)))
    (stop : st.remaining = 0 ∨ e.ordinary ids pos b args (dispatchState st) = none) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st = none := by
  rw [dispatch.ordinaryRange read]
  rcases stop with short | rejected
  · rw [if_pos short]
  rw [rejected, Option.bind_none, ite_self]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
