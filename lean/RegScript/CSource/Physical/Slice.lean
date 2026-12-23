import RegScript.CSource.Physical.Consume
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Value.SliceOutput

namespace RegScript.CSource.Physical
open VM ReleaseWords

namespace Slice

/-- Once the output debit has succeeded, a scalar operand can be
loaded and copied into the zero-padded 255-byte scratch area. -/
def checked (dst : Nat) (v : Bytes) (bytes : Bool) (start len : Nat) (width : UInt8) :
    ReleaseMachine.Op Unit := do
  let out ← liftM (SliceBuffer.output v (List.replicate 255 0) bytes start len width)
  ReleaseMachine.write dst out

theorem checked_eq (dst : Nat) (v : Bytes) (bytes : Bool) (start len : Nat) (width : UInt8) :
    checked dst v bytes start len width = (do
      let out ← liftM (ReleaseMachine.sliceOut true v bytes start len width.toNat)
      ReleaseMachine.write dst out) := by
  rw [checked,SliceBuffer.output_eq _ _ _ _ _ _ List.length_replicate]

def operation (program : Bytes) (form : ReleaseSliceFields.Form) (ord : Option Nat) (dst : Nat) :
    ReleaseMachine.Op Unit := do
  let raw ← ReleaseMachine.takeCode (ReleaseSliceFields.size form)
  let spec ← liftM (ReleaseSliceFields.decode form raw)
  let start ← liftM (spec.offset ord)
  guard (0 < spec.width ∧ spec.width ≤ 520)
  if spec.program then
    ReleaseMachine.debit (units spec.width)
    guard (start + spec.length ≤ program.length)
    ReleaseMachine.write dst ((program.drop start).take spec.length)
  else
    guard (spec.width ≤ 255)
    let width := spec.width.toUInt8
    ReleaseMachine.debit (ReleaseFieldOps.sliceCharge width)
    let v ← ReleaseMachine.source ord spec.selector
    checked dst v spec.bytes start spec.length width

theorem operation_eq (program : Bytes) (form : ReleaseSliceFields.Form) (ord : Option Nat) (dst : Nat) :
    operation program form ord dst = ReleaseMachine.slice true program form ord dst := by
  simp only [operation,checked_eq,ReleaseMachine.slice,ReleaseEffects.takeCode_eq,
    ReleaseEffects.choose_eq,ReleaseMachine.effects,if_true]

end Slice

def slice (program : Bytes) (form : ReleaseSliceFields.Form) (ord : Option Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.slice true program form ord dst) := by
  rw [← Slice.operation_eq]
  unfold Slice.operation Slice.checked
  opcodeSteps
  dsimp only
  opcodeSteps

end RegScript.CSource.Physical
