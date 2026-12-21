import RegScript.RVReader

namespace RegScript.RVVector
open RV64 RVReader

/-- The incoming stack pointer is frame + 32. The compiler spills ra
and s0 above a one-byte local used for the vector count. -/
def restore (regs : Registers) (frame : Nat) : List Event :=
  [.read 8 (frame+24) (regs 1), .read 8 (frame+16) (regs 8)]

def afterByte (regs : Registers) (frame r data pos : Nat) (wire : Bytes) :=
  match wire with
  | [] => restore regs frame
  | b :: bs =>
    .read 1 (frame+15) b.toNat ::
      (takeEvents r 0 data (pos+1) b.toNat bs ++ restore regs frame)

def afterTake (regs : Registers) (frame r data pos n : Nat) (wire : Bytes) :=
  if n ≤ wire.length then
    byteEvents r (frame+15) data (pos+n) (wire.drop n) ++
      afterByte regs frame r data (pos+n) (wire.drop n)
  else restore regs frame

def events (regs : Registers) (frame r data pos n : Nat) (wire : Bytes) :=
  .write 8 (frame+24) (regs 1) :: .write 8 (frame+16) (regs 8) ::
    (takeEvents r 0 data pos n wire ++ afterTake regs frame r data pos n wire)

end RegScript.RVVector
