import WalkExecArgRead

/-! A live register reads the shadow only when its dirty bit is set.
  An ordinary slot must be clean. Preserved slots can still read
  the original bytes before their first write. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {file : Register → Bytes} {i j src : Nat} {flag : Bool}

def dirtyBit (v : Registers) (m : RAM) (i : Nat) := (readLE m 2 (v 2+10058)).testBit i

def regLength (v : Registers) (workspace i : Nat) (flag : Bool) :=
  (if flag then v 2+10560 else workspace+2016) + 2 * i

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

theorem SlotValue.keep (slot : SlotValue v m workspace width i flag value)
    (lengths : ∀ k, regLength v workspace i flag ≤ k →
      k < regLength v workspace i flag + 2 → a k = m k)
    (data : ∀ k, regBytes v workspace width i flag ≤ k →
      k < regBytes v workspace width i flag + value.length → a k = m k) :
    SlotValue v a workspace width i flag value :=
  ⟨slot.fits, (read_same _ _ lengths).trans slot.length, slot.bytes.keep data⟩

def SameRegisters (v : Registers) (workspace width : Nat) (a m : RAM) :=
  ∀ k, (v 2+10056 ≤ k ∧ k < v 2+10060) ∨ (v 2+10560 ≤ k ∧ k < v 2+18390) ∨
    (workspace+2016 ≤ k ∧ k < workspace+2046) ∨
    (workspace+4080 ≤ k ∧ k < workspace+4080+15*width) → a k = m k

theorem RegisterView.keep (view : RegisterView v m workspace width file)
    (same : SameRegisters v workspace width a m) : RegisterView v a workspace width file := by
  have dirty : readLE a 2 (v 2+10058) = readLE m 2 (v 2+10058) :=
    read_same _ _ fun k lo hi => same k (.inl (by omega))
  have flags : readLE a 2 (v 2+10056) = readLE m 2 (v 2+10056) :=
    read_same _ _ fun k lo hi => same k (.inl (by omega))
  constructor
  · intro r
    unfold ordinarySlot dirtyBit
    rw [dirty, flags]
    exact view.clean r
  intro r
  have bound := CellWrite.residentBound (index := r.val) (width := width) r.isLt
  have slot := view.live r
  rw [show dirtyBit v a r.val = dirtyBit v m r.val by unfold dirtyBit; rw [dirty]]
  generalize dirtyBit v m r.val = b at slot ⊢
  have fits := slot.fits
  cases b <;> apply slot.keep <;> intro k lo hi <;> apply same <;>
    simp only [regLength, regBytes, CellWrite.payload, CellWrite.residentPtr,
      Bool.false_eq_true, ↓reduceIte] at lo hi fits <;> omega

theorem LiteralAt.copy {dst : Nat}
    (input : LiteralAt m src value) (written : ∀ i, i < value.length → a (dst + i) = m (src + i)) :
    LiteralAt a dst value := by
  intro i b found
  have := input i b found
  simpa only [readLE, written i (List.getElem?_eq_some_iff.mp found).choose] using this

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
