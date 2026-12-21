import RegScript.Policy
import RegScript.WalkerAtom

namespace RegScript.Walker
open VM

def step (ctx : Context) (ords : List Nat) (offset : Nat) (header : UInt8)
    (args : Bytes) (st : Machine) : Option Machine :=
  if header.toNat / 16 = 11 then
    policy ctx ⟨[], 0, ords⟩ offset (header.toNat % 16) args st
  else atom ctx offset ords.head? header args st

theorem step_eq (ctx : Context) (wire : Bytes) (code : List Wire.Instr)
    (ords : List Nat) (offset : Nat) (header : UInt8) (args : Bytes) (st : Machine) :
    step ctx ords offset header args st =
      if header.toNat / 16 = 11 then
        policy ctx ⟨code, wire.length, ords⟩ offset (header.toNat % 16) args st
      else base ctx offset ords.head? header args st := by
  unfold step
  rw [atom_eq]
  rfl

end RegScript.Walker
