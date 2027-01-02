import CellWriteResidentData
import RegScript.ReleaseBatch
import RegScript.Model

/-! Shared caller and register layout for reads and writes in the
  current pooled verifier. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

open ReleaseBatch

noncomputable section

structure DequeCaller (domain : Nat → Prop) (v caller : Registers) (pc : Nat) : Prop where
  fits : ∀ i, caller i < 2^64
  link : caller 1 = address pc
  top : v 2+22576 = caller 2
  state : v 12 = v 2+10560
  machine : v 10 = caller 10
  low : 4016 ≤ v 2
  stack : Mapped domain (4016+22576) (v 2-4016)
  high : caller 2 ≤ caller 10
  room : caller 10+352 ≤ 2^64
  mapped : Mapped domain 352 (caller 10)

def OutsideDeque (v : Registers) (p size : Nat) :=
  (p+size ≤ v 2-4016 ∨ v 2+22576 ≤ p) ∧ (p+size ≤ v 10 ∨ v 10+352 ≤ p)

def workspaceSize (slots width : Nat) := 3080+15*width+slots*width

structure ArenaSpace (domain : Nat → Prop) (v : Registers) (workspace slots width : Nat) : Prop where
  small : slots ≤ 1000
  widthBound : 0 < width ∧ width ≤ 520
  room : workspace+workspaceSize slots width ≤ 2^64
  mapped : Mapped domain (workspaceSize slots width) workspace
  safe : OutsideDeque v workspace (workspaceSize slots width)

def poolBase (v : Registers) := v 2+8184

structure RegisterFields (v : Registers) (m : RAM) (workspace width : Nat) : Prop where
  pool : readLE m 8 (v 10+344) = poolBase v
  shadow : readLE m 8 (v 2+10048) = v 2+10560
  pointer : readLE m 8 (v 10) = workspace
  size : readLE m 4 (workspace+3076) = width

def ordinarySlot (v : Registers) (m : RAM) (index : Nat) :=
  2 ^ index &&& readLE m 2 (v 2+10056) = 0

instance (v : Registers) (m : RAM) (index : Nat) : Decidable (ordinarySlot v m index) := by
  unfold ordinarySlot
  infer_instance

def LiteralAt (m : RAM) (p : Nat) (value : Bytes) :=
  ∀ i b, value[i]? = some b → readLE m 1 (p + i) = b.toNat

def dirtyBit (v : Registers) (m : RAM) (i : Nat) := (readLE m 2 (v 2+10058)).testBit i

def regLength (v : Registers) (workspace i : Nat) (flag : Bool) :=
  (if flag then v 2+10560 else workspace+1036) + 2 * i

def regBytes (v : Registers) (workspace width i : Nat) (flag : Bool) :=
  if flag then CellWrite.payload (v 2+10560) i else CellWrite.residentPtr workspace width i

structure SlotValue (v : Registers) (m : RAM) (workspace width i : Nat) (flag : Bool)
    (value : Bytes) : Prop where
  fits : value.length ≤ if flag then 520 else width
  length : readLE m 2 (regLength v workspace i flag) = value.length
  bytes : LiteralAt m (regBytes v workspace width i flag) value

structure RegisterView (v : Registers) (m : RAM) (workspace width : Nat)
    (file : Register → Bytes) : Prop where
  clean : ∀ r : Register, ordinarySlot v m r.val → dirtyBit v m r.val = false
  live : ∀ r : Register, SlotValue v m workspace width r.val (dirtyBit v m r.val) (file r)

structure CallRegisters (v : Registers) (m : RAM) (workspace width : Nat)
    (file : Register → Bytes) : Prop where
  fields : RegisterFields v m workspace width
  view : RegisterView v m workspace width file

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
