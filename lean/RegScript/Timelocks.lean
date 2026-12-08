import RegScript.WireTemplate

namespace RegScript.Proof
open Wire (Instr)

/-- For one transaction field, record whether any structural path uses its
height unit, its time unit, or both on the same path. -/
private structure LockUse where
  height : Bool := false
  time : Bool := false
  mixed : Bool := false

private def LockUse.alternative (a b : LockUse) : LockUse :=
  ⟨a.height || b.height, a.time || b.time, a.mixed || b.mixed⟩

private def LockUse.followedBy (a b : LockUse) : LockUse :=
  { a.alternative b with
    mixed := a.mixed || b.mixed || (a.height && b.time) || (a.time && b.height) }

mutual
  private def locksInCode (heightOp timeOp : UInt8) : List Instr → LockUse
    | [] => {}
    | i :: rest => (locksInInstr heightOp timeOp i).followedBy (locksInCode heightOp timeOp rest)

  private def locksInInstr (heightOp timeOp : UInt8) : Instr → LockUse
    | .op _ 0xb0 [op, _] => ⟨op == heightOp, op == timeOp, false⟩
    | .op .. => {}
    | .branch _ yes no => (locksInCode heightOp timeOp yes).alternative (locksInCode heightOp timeOp no)
    | .loop count _ body =>
      let use := locksInCode heightOp timeOp body
      if count = 0 then {} else if count = 1 then use else use.followedBy use
end

/-- Structural counterpart of Miniscript's `k`. On each path the absolute
lock checks use compatible units, and so do the relative lock checks.
Different IF arms may use different units. Separate loop iterations can
take different arms. Branch conditions are treated as independent choices. -/
def CompatibleTimelocks (wire : Bytes) : Prop :=
  match Wire.scan wire with
  | .program code =>
    (locksInCode 0x11 0x1c code).mixed = false ∧ (locksInCode 0x12 0x1d code).mixed = false
  | _ => False

theorem signed_compatibleTimelocks (digest : Bytes) (hd : digest.length = 20) :
    CompatibleTimelocks (encodeKeyHashSignature digest) := by
  unfold CompatibleTimelocks
  rw [Wire.scan_signedCode digest hd]
  exact ⟨rfl, rfl⟩

end RegScript.Proof
