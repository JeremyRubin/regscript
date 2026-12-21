import RegScript.Nano.Bank
import RegScript.Nano.Arithmetic
import RegScript.Nano.Meter.ExecMeter

namespace RegScript.NanoBase.Registers
open ReleaseMachine

abbrev File := Register → Bytes

private def row (file : File) (i : Nat) : Option Bytes :=
  if h : i < 15 then some (file ⟨i,h⟩) else none

def read (file : File) (r : Register) : Bytes :=
  (Bank.fetch (row file) (Bank.digits 4 r.val) 0).getD []

theorem read_eq (file : File) (r : Register) : read file r = file r := by
  simp [read, Bank.fetch_eq, Bank.digits_decode 4 r.val (by omega), row, r.isLt]

/-- Address the destination once per lookup. Only a miss reads the
previous file, so an earlier write is visited at most once. -/
def put (file : File) (dst : Register) (v : Bytes) : File :=
  (Bank.fetch (fun i => if i < 15 then
    some (fun r : Register => if r.val = i then v else file r) else none)
      (Bank.digits 4 dst.val) 0).getD file

theorem put_eq (file : File) (dst : Register) (v : Bytes) (r : Register) :
    put file dst v r = if r.val = dst.val then v else file r := by
  simp [put, Bank.fetch_eq, Bank.digits_decode 4 dst.val (by omega), dst.isLt]

/-- Capture the vector while constructing the next machine state. Placing
the conversion inside a register lookup would rebuild it on each read. -/
def store (s : State) (dst : Register) (v : Bytes) : State :=
  let slots := Vector.ofFn (put s.registers dst v)
  {s with registers := slots.get}

theorem store_eq (s : State) (dst : Register) (v : Bytes) :
    store s dst v = {s with registers := fun r => if r.val = dst.val then v else s.registers r} := by
  simp only [store, State.mk.injEq, and_true]
  funext r
  simp [Vector.get, put_eq]
  rfl

private def addressPins : List (Fin 20) := [0,1,2,3]
private def cell (i : Nat) : Option (Fin 20) :=
  if h : i < 15 then some ⟨4+i, by omega⟩ else none

private def plane (file : File) (i : Register) (lane : Bytes → Bool) (src : Bool) : Frame 20 :=
  fun r =>
    if r.val < 4 then (Bank.digits 4 i.val)[r.val]?.getD false
    else if h : r.val < 19 then lane (file ⟨r.val-4, by omega⟩) else src

private theorem pins (file : File) (i : Register) (lane : Bytes → Bool) (src : Bool) :
    addressPins.map (plane file i lane src) = Bank.digits 4 i.val := by rfl

private theorem addr (file : File) (i : Register) (lane : Bytes → Bool) (src : Bool) :
    address addressPins 0 (plane file i lane src) = i.val := by
  have h := Bank.digits_decode 4 i.val (by omega)
  rw [← pins file i lane src] at h
  simpa only [Bank.number, List.foldl_map, address] using h

/-- A row can be projected to any bit of its payload or its length.
Existing contents of the output register are irrelevant. -/
theorem read_lane (file : File) (i : Register) (lane : Bytes → Bool) (prior : Bool) :
    (run (loadBit addressPins cell 19) (plane file i lane prior)).map (· 19) =
      some (lane (read file i)) := by
  rw [loadBit_eq, addr, read_eq]
  simp [cell, i.isLt, plane, show ¬4+i.val < 4 by omega, show 4+i.val < 19 by omega]

/-- Snapshot the source before the write, including a source that was read
from the destination. Check every observable register after the write. -/
theorem put_lane (file : File) (dst : Register) (v : Bytes) (lane : Bytes → Bool) (r : Register) :
    (run (storeBit addressPins cell 19) (plane file dst lane (lane v))).map
      (fun s => s ⟨4+r.val, by omega⟩) = some (lane (put file dst v r)) := by
  rw [storeBit_eq, addr, put_eq]
  by_cases same : r.val = dst.val <;>
    simp [cell, dst.isLt, plane, same, show ¬4+r.val < 4 by omega, show 4+r.val < 19 by omega] <;> rfl

/-- Once instruction operands have been decoded, a register transfer has
two fixed pins. The scalar program below keeps all fifteen live values in
one frame across transfers, including chains with aliased endpoints. -/
inductive Transfer where
  | write (dst : Register) (value : Bytes)
  | move (dst src : Register)

def transfer (f : File) : Transfer → File
  | .write dst v => put f dst v
  | .move dst src => put f dst (read f src)

def compileTransfers (lane : Bytes → Bool) : List Transfer → Body 15
  | [] => .skip
  | .write dst v :: rest => .seq (.literal dst (lane v)) (compileTransfers lane rest)
  | .move dst src :: rest => .seq (copyBit dst src) (compileTransfers lane rest)

theorem transfers_eq (ops : List Transfer) (f : File) (lane : Bytes → Bool) :
    run (compileTransfers lane ops) (fun r => lane (f r)) =
      some (fun r => lane ((ops.foldl transfer f) r)) := by
  induction ops generalizing f with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | write dst v =>
      have next : (fun i : Register => if i = dst then lane v else lane (f i)) =
          fun i => lane (put f dst v i) := by
        funext i; by_cases same : i = dst <;> simp [put_eq, same, Fin.val_inj]
      simp only [compileTransfers, run, Option.bind_some, List.foldl_cons, transfer, next, ih]
    | move dst src =>
      have next : (fun i : Register => if i = dst then lane (f src) else lane (f i)) =
          fun i => lane (put f dst (read f src) i) := by
        funext i; by_cases same : i = dst <;> simp [put_eq, read_eq, same, Fin.val_inj]
      simp only [compileTransfers, run, copyBit_eq, Option.bind_some, List.foldl_cons, transfer, next, ih]

def readState (s : State) (r : Register) := read s.registers r
theorem readState_eq (s : State) (r : Register) : readState s r = s.registers r := read_eq _ _

/-- Public budgets fit the physical meter. The arbitrary-state refinement
also covers larger naturals passed to the internal step interface. -/
def debit (n : Nat) : Op Unit := fun s =>
  if s.remaining < 2^32 then do
    guard (n < 2^32)
    let t ← ExecMeter.evaluate (ExecMeter.ofState s) ⟨n.toUInt32,0,0,0⟩
    return ((), {s with remaining := t.remaining.toNat})
  else if Arithmetic.lt s.remaining n then none
  else some ((), {s with remaining := Arithmetic.sub s.remaining n})

theorem debit_eq : debit = ReleaseMachine.debit := by
  funext n s
  by_cases budget : s.remaining < 2^32
  · by_cases cost : n < 2^32
    · have stage := ExecMeter.state_step s n 0 0 0 budget cost
      change ExecMeter.evaluate (ExecMeter.ofState s) ⟨n.toUInt32,0,0,0⟩ = _ at stage
      simp only [Nat.add_zero] at stage
      simp only [debit,budget,if_true,guard,cost,pure,bind,Option.bind_some,stage,ReleaseMachine.debit]
      split <;> rename_i h
      · simp [ExecMeter.ofState,UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) budget : s.remaining-n < 2^32)]
      · rfl
    · simp [debit,budget,cost,guard,failure,ReleaseMachine.debit,show ¬ n ≤ s.remaining by omega]
  · by_cases funded : n ≤ s.remaining <;> simp [debit,budget,ReleaseMachine.debit,funded,
      show (s.remaining < n) ↔ ¬n ≤ s.remaining by omega]

end RegScript.NanoBase.Registers
