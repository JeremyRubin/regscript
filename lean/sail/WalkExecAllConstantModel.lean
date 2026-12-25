import WalkExecAllMovePushModel
import WalkExecAllLiteralParsed
import WalkExecCopyReplay
import WalkExecStringTable

/-! Literal and table constants share the writer, including destination
  15. A literal must fit the cell before its work can be charged. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def writeValue (st : State) (b : UInt8) (xs : Bytes) : Option State :=
  if b.toNat % 16 = 15 then pushHead st xs
  else some {st with registers := copyFile st.registers b xs}

theorem writeValue.store (st : State) (b : UInt8) (xs : Bytes) (fits : xs.length ≤ 520) :
    (do
      let (_, u) ← ReleaseMachine.write (b.toNat % 16) xs {st with code := []}
      guard u.code.isEmpty
      return u) = writeValue {st with code := []} b xs := by
  unfold writeValue
  split
  · next dst => rw [dst]; exact pushHead.store st xs
  have small : b.toNat % 16 < 15 := by omega
  simp [ReleaseMachine.write, Nat.ne_of_lt small, small, fits, guard, pure]
  rfl

def pricedWrite (st : State) (b : UInt8) (xs : Bytes) (cost : Nat) : Option State :=
  if xs.length ≤ 520 then
    if cost ≤ st.remaining then writeValue {st with remaining := st.remaining-cost} b xs
    else none
  else none

structure ConstantEffects (effects : ReleaseControl.Effects State) (bytes : List Nat) : Prop where
  literal : ∀ (ords : List Nat) (pos : Nat) (b : UInt8) (args xs : Bytes) (st : State),
    b.toNat / 16 = 2 → args.head? ≠ some 255 →
    VM.readCompact args = some (xs.length,xs) → st.code = [] →
    effects.ordinary ords pos b args st = pricedWrite st b xs (VM.units xs.length)
  special : ∀ (ords : List Nat) (pos : Nat) (b id : UInt8) (st : State),
    b.toNat / 16 = 2 → id.toNat ≤ ReleaseConstantFields.lastID → st.code = [] →
    effects.ordinary ords pos b [255,id] st = pricedWrite st b (specialBytes bytes id) 4

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
