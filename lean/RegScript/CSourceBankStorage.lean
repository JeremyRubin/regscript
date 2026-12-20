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

theorem value_source : ∃ size32,
    cTree! "memory.c" "deque_value" [] = format.valueTree size32 := by
  first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩

theorem store_source : ∃ size32 name,
    cTree! "memory.c" "deque_store" ["-D_FORTIFY_SOURCE=0"] = format.storeTree size32 name := by
  first
  | exact ⟨false,.native,rfl⟩
  | exact ⟨false,.ulong,rfl⟩
  | exact ⟨true,.native,rfl⟩
  | exact ⟨true,.uint,rfl⟩

theorem push_source : cTree! "memory.c" "deque_push" [] = ringProgram.pushTree := rfl
theorem pop_source : cTree! "memory.c" "deque_pop" [] = ringProgram.popTree := rfl
theorem peek_source : cTree! "memory.c" "rs_deque_peek" [] = ringProgram.peekTree := rfl

/-- Backed source bytes are snapshotted by memmove. The register and byte
services ensure writes to a variable slot's two-byte header cannot alias
the borrowed payload. The payload itself may overlap its destination. -/
def put (s : Shape) (old : Slot) (v : Bytes) (k : Nat) : UInt8 :=
  format.put s.stride s.width old v k

theorem put_eq (s : Shape) (old : Slot) (v : Bytes) : put s old v = writeValue s old v := by
  funext k
  cases h : s.isVariable <;> simp [put, SlotCodec.put, format, writeValue, Shape.stride, h, Nat.shiftRight_eq_div_pow]

structure Resident where
  arena : Arena
  first : Nat
  count : Nat

def Resident.view (r : Resident) (offset : Nat) (s : Shape) : Ring :=
  ⟨r.first, r.count, project r.arena offset s.stride⟩

/-- The bank ID has already selected a descriptor. The failing-ID branch
rejects before either the resident or the logical bank is consulted. -/
private def denied (r : Resident) (s : Shape) (ow : Bool) (v : Bytes) : Bool :=
  SlotCodec.reject s.stride s.width v.length || (!ow && r.count == s.capacity)

private theorem gate_eq (r : Resident) (s : Shape) (ow : Bool) (v : Bytes) :
    Bool.not (denied r s ow v) = (s.accepts v && (ow || r.count != s.capacity)) := by
  cases var : s.isVariable <;> cases ow <;> by_cases h : r.count = s.capacity <;>
    by_cases a : v.length = s.width <;> by_cases b : v.length ≤ s.width <;>
    simp_all [denied, SlotCodec.reject, Shape.stride, Shape.accepts, bne_eq, Bool.beq_eq_decide_eq, Nat.not_lt_of_ge]

def push (r : Resident) (offset : Nat) (s : Shape) (ow : Bool) (v : Bytes) : Option Resident := do
  guard (Bool.not (denied r s ow v))
  let dest := Deque.index r.first (ringProgram.push.eval r.count 0) s.capacity
  let old := project r.arena offset s.stride dest
  let arena := replaceSlot r.arena offset s.stride dest (put s old v)
  if r.count < s.capacity then return ⟨arena,r.first,r.count+1⟩
  else return ⟨arena,ringProgram.advance Deque.index r.first s.capacity,r.count⟩

theorem push_ring (r : Resident) (o : Nat) (s : Shape) (ow : Bool) (v : Bytes) :
    (push r o s ow v).map (·.view o s) = (r.view o s).push s ow v := by
  simp only [push, Ring.push, Resident.view, gate_eq, put_eq, RingProgram.advance, ringProgram,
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
