import RegScript.BankStorageSource
import RegScript.BankArena
import RegScript.BankRemoval

namespace RegScript.CSource.DeclaredBanks
open RegScript.BankStorage
open RestrictedC

set_option maxRecDepth 4096

def importedSlot := cTree! "memory.c" "deque_slot" []

theorem slot_source : BankAddress.readSlot importedSlot = some slotProgram :=
  (BankAddress.slot_iff _ _).mpr rfl

def slotCode := (BankAddress.readSlot importedSlot).get (by rw [slot_source]; rfl)

theorem slot_code : slotCode = slotProgram :=
  Option.some.inj ((Option.some_get _).trans slot_source)

/-- Backed source bytes are snapshotted by memmove. The register and byte
services ensure writes to a variable slot's two-byte header cannot alias
the borrowed payload. The payload itself may overlap its destination. -/
def put (s : Shape) (old : Slot) (v : Bytes) (k : Nat) : UInt8 :=
  codec.put s.stride s.width old v k

theorem put_eq (s : Shape) (old : Slot) (v : Bytes) : put s old v = writeValue s old v := by
  funext k
  cases h : s.isVariable <;> simp [put, codec_eq, SlotCodec.put, format, writeValue, Shape.stride, h, Nat.shiftRight_eq_div_pow]

structure Resident where
  arena : Arena
  first : Nat
  count : Nat

def Resident.view (r : Resident) (offset : Nat) (s : Shape) : Ring :=
  ⟨r.first, r.count, project r.arena offset s.stride⟩

/-- The bank ID has already selected a descriptor. The failing-ID branch
rejects before either the resident or the logical bank is consulted. -/
def pushDenied (r : Resident) (s : Shape) (ow : Bool) (v : Bytes) : Bool :=
  SlotCodec.reject s.stride s.width v.length || (!ow && r.count == s.capacity)

private theorem gate_eq (r : Resident) (s : Shape) (ow : Bool) (v : Bytes) :
    Bool.not (pushDenied r s ow v) = (s.accepts v && (ow || r.count != s.capacity)) := by
  cases var : s.isVariable <;> cases ow <;> by_cases h : r.count = s.capacity <;>
    by_cases a : v.length = s.width <;> by_cases b : v.length ≤ s.width <;>
    simp_all [pushDenied, SlotCodec.reject, Shape.stride, Shape.accepts, bne_eq, Bool.beq_eq_decide_eq, Nat.not_lt_of_ge]

def push (r : Resident) (offset : Nat) (s : Shape) (ow : Bool) (v : Bytes) : Option Resident := do
  guard (Bool.not (pushDenied r s ow v))
  let dest := Deque.index r.first (ring.push.eval r.count 0) s.capacity
  let old := project r.arena offset s.stride dest
  let arena := replaceSlot r.arena offset s.stride dest (put s old v)
  if r.count < s.capacity then return ⟨arena,r.first,r.count+1⟩
  else return ⟨arena,ring.advance Deque.index r.first s.capacity,r.count⟩

theorem push_ring (r : Resident) (o : Nat) (s : Shape) (ow : Bool) (v : Bytes) :
    (push r o s ow v).map (·.view o s) = (r.view o s).push s ow v := by
  simp only [push, Ring.push, Resident.view, gate_eq, put_eq, RingProgram.advance, ring_eq, ringProgram,
    RingPosition.eval]
  by_cases ok : (s.accepts v && (ow || r.count != s.capacity)) = true
  · have store := store_refines r.arena o (Deque.index r.first r.count s.capacity) s v (Bool.and_eq_true_iff.mp ok).1
    by_cases space : r.count < s.capacity <;> simp [guard, ok, space, store]
  · simp [guard, ok, failure]

theorem push_list (r : Resident) (o : Nat) (s : Shape) (ow : Bool) (v : Bytes)
    (valid : (r.view o s).valid s) :
    (push r o s ow v).map (fun next => (next.view o s).view s) =
      BankStorage.push s ow v ((r.view o s).view s) := by
  rw [← push_eq _ _ _ _ valid, ← push_ring]
  simp [Function.comp_def]

end RegScript.CSource.DeclaredBanks
