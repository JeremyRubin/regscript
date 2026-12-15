import RegScript.NanoBank
import RegScript.NanoArithmetic
import RegScript.ReleaseMachine

namespace RegScript.NanoBase.Registers
open ReleaseMachine

abbrev File := Register → Bytes

private def row (file : File) (i : Nat) : Option Bytes :=
  if h : i < 15 then some (file ⟨i,h⟩) else none

def read (file : File) (r : Register) : Bytes :=
  (Bank.fetch (row file) (Bank.digits 4 r.val) 0).getD []

theorem read_eq (file : File) (r : Register) : read file r = file r := by
  simp [read, Bank.fetch_eq, Bank.digits_decode 4 r.val (by omega), row, r.isLt]

/-- Materialize the fixed fifteen rows after each write so later reads do
not traverse a chain of closures left by overwritten registers. -/
def put (file : File) (dst : Register) (v : Bytes) : File :=
  let next := (Bank.fetch (fun i => if i < 15 then
    some (fun r : Register => if r.val = i then v else file r) else none)
      (Bank.digits 4 dst.val) 0).getD file
  let slots := Array.ofFn next
  fun r => slots[r.val]?.getD []

theorem put_eq (file : File) (dst : Register) (v : Bytes) (r : Register) :
    put file dst v r = if r.val = dst.val then v else file r := by
  simp [put, Bank.fetch_eq, Bank.digits_decode 4 dst.val (by omega), dst.isLt]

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

def readState (s : State) (r : Register) := read s.registers r
theorem readState_eq (s : State) (r : Register) : readState s r = s.registers r := read_eq _ _

def debit (n : Nat) : Op Unit := fun s =>
  if Arithmetic.lt s.remaining n then none
  else some ((), {s with remaining := Arithmetic.sub s.remaining n})

theorem debit_eq : debit = ReleaseMachine.debit := by
  funext n s
  by_cases funded : n ≤ s.remaining <;> simp [debit, ReleaseMachine.debit, funded,
    show (s.remaining < n) ↔ ¬n ≤ s.remaining by omega]

end RegScript.NanoBase.Registers
