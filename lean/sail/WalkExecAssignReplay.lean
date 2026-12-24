import WalkExecMeteredCost

/-! A packed MOVE of a literal charges one dispatch and one
  unit for the byte. The next instruction reads the updated register. -/
namespace RegScript.RV64.SailProof.WalkBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier

namespace Preflight

open ReleaseBatch

variable {bs : Bytes} {b sel : UInt8} {st : ReleaseMachine.State}
  {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

def assignFile (file : Register → Bytes) (b sel : UInt8) : Register → Bytes :=
  fun r => if r.val = b.toNat % 16 then [(sel.toNat-16).toUInt8] else file r

def assignTest (dir : ReleaseControl.Directory) (b sel : UInt8) : Tests :=
  Tests.sources (assignFile (fun _ => []) b sel) (ReleaseInterpreter.initialBanks dir.banks)

def AssignEffects (e : ReleaseControl.Effects ReleaseMachine.State) :=
  ∀ (ords : List Nat) (pos : Nat) (b sel : UInt8) (st : ReleaseMachine.State),
    b.toNat / 16 = 11 → b.toNat % 16 < 15 → 16 ≤ sel.toNat → sel.toNat < 32 →
    st.code = [] → e.ordinary ords pos b [0x15,sel] st =
      meteredCost 1 0 {st with registers := assignFile st.registers b sel}

theorem assignFrame (dir : ReleaseControl.Directory) (definition : Option Nat)
    (loops : Nat) (family : b.toNat / 16 = 11) :
    ReleaseControl.frame dir definition loops b (0x15::sel::bs) =
      some (.ordinary (.op [0x15,sel] bs)) := by
  have ne (n : UInt8) (small : n.toNat < 176) : b ≠ n := by rintro rfl; omega
  simp [ReleaseControl.frame, family, ne 0x5c (by decide), ne 0x5e (by decide),
    ne 0x5d (by decide), ne 0x53 (by decide)]
  change (Wire.policyFrame b (0x15::sel::bs)).bind
    (fun x => some (ReleaseControl.Frame.ordinary x)) = _
  simp [Wire.policyFrame]
  rfl

theorem MeteredEffects.assign (model : MeteredEffects e) (move : AssignEffects e)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (ords : List Nat) (ifs pos : Nat) (clean : st.code = []) :
    ReleaseReplay.enter e call ords ifs pos b st (.ordinary (.op [0x15,sel] bs)) =
      (meteredCost 2 1 {st with registers := assignFile st.registers b sel}).map .atom := by
  rw [ReleaseReplay.enter, model.debit, ReleaseMachine.debit]
  split
  · rename_i funded
    simp only [Option.map_some, bind, Option.bind_some, model.dispatch,
      move ords pos b sel {st with remaining := st.remaining-1, dispatched := st.dispatched+1}
        family dst lo hi clean, pure, meteredCost,
      show 1 ≤ st.remaining-1 ↔ 2 ≤ st.remaining by omega, Nat.sub_sub, Nat.add_zero]
    split <;> rfl
  simp [meteredCost, show ¬2 ≤ st.remaining by omega]

theorem MeteredEffects.assignRange (model : MeteredEffects e) (move : AssignEffects e)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (dir : ReleaseControl.Directory) (definition : Option Nat)
    (fuel pos : Nat) (d : ReleaseControl.Depth) (ords : List Nat) (ifs : Nat)
    (clean : st.code = []) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::0x15::sel::bs) ords ifs st =
      (meteredCost 2 1 {st with registers := assignFile st.registers b sel}).bind
        (ReleaseReplay.range dir definition e call fuel (pos+3) d bs ords ifs) := by
  rw [ReleaseReplay.range, assignFrame _ _ _ family]
  simp only [bind, Option.bind_some, model.assign move family dst lo hi ords ifs pos clean,
    Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
  rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
