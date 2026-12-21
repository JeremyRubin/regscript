import RegScript.Nano.Base
import RegScript.Nano.Encoding.UlebPacket

namespace RegScript.NanoBase.Uleb

/-- Bit 7 records continuation. Masking it leaves the seven payload bits
in place. Bit 8 preserves continuation across the destructive mask. -/
def digit : Body 9 :=
  .branch 7 (.seq (.literal 8 true) (.literal 7 false)) (.literal 8 false)

private def input (b : UInt8) : Frame 9 := fun i => b.toBitVec.getLsbD i.val

private def payload (s : Frame 9) : Nat :=
  (List.finRange 8).foldr (fun i high => (s ⟨i.val, by omega⟩).toNat + 2*high) 0

def decode (b : UInt8) : Option (Bool × Nat) :=
  (run digit (input b)).map fun s => (s 8, payload s)

theorem decode_eq (b : UInt8) :
    decode b = some (decide (128 ≤ b.toNat), b.toNat % 128) := by
  have all : ∀ i : Fin 256, decode i.val.toUInt8 =
      some (decide (128 ≤ i.val), i.val % 128) := by decide +kernel
  simpa using all b.toFin

def u32 (bs : List UInt8) := Packet.read bs

theorem u32_eq : u32 = ReleaseBatch.u32 := Packet.read_eq

end RegScript.NanoBase.Uleb
