import RegScript.NanoAddress
import RegScript.NanoBytes
import RegScript.FourHWire

namespace RegScript.NanoBase.Auth

private def bitRead (b : UInt8) (i : Fin 8) : Nat :=
  (run (.branch i .skip .reject) (fun j : Fin 8 => b.toBitVec.getLsbD j.val)).isSome.toNat

private theorem bitRead_eq (b : UInt8) (i : Fin 8) :
    bitRead b i = (b.toNat >>> i.val) % 2 := by
  have h : ∀ bb : Fin 256, ∀ ii : Fin 8, bitRead bb.val.toUInt8 ii = (bb.val >>> ii.val) % 2 := by
    decide +kernel
  simpa using h b.toFin i

def bits (n : Nat) : FourHWire.Read Nat := fun c => do
  guard (c.bit + n ≤ c.bytes.size * 8)
  let mut value := 0
  for i in [:n] do
    let pos := c.bit + i
    let bit := bitRead c.bytes[pos / 8]! ⟨pos % 8, Nat.mod_lt _ (by decide)⟩
    value := value + (bit <<< i)
  return (value, { c with bit := c.bit + n })

theorem bits_eq : bits = FourHWire.bits := by
  funext n c
  simp only [bits, FourHWire.bits, bitRead_eq]

def declaredSize (item : ByteArray) : Option Nat := do
  let tag ← item[0]?
  guard (byteEq tag 4)
  return (← bits 22 ⟨item, 8⟩).1

theorem declaredSize_eq : declaredSize = FourHWire.declaredSize := by
  funext item
  cases tag : item[0]? with
  | none => simp [declaredSize, FourHWire.declaredSize, tag, guard, failure]
  | some b => simp [declaredSize, FourHWire.declaredSize, tag, byteEq_eq, bits_eq]

def decode (item : ByteArray) (physical : Nat) : Option Bytes := do
  let size ← declaredSize item
  if item.size ≤ physical ∧ physical ≤ 4000000 ∧ size ≤ min 4000000 (16 * physical) then
    let ts ← FourHWire.readCommands item size
    return (← FourH.execute size {} [] ts).reverse
  else none

theorem decode_eq : decode = FourHWire.decode := by
  funext item physical
  simp only [decode, FourHWire.decode, declaredSize_eq]

end RegScript.NanoBase.Auth
