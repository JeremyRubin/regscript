import RegScript.Execute

namespace RegScript.VM
open PolicyNumber

-- -2^63 needs nine bytes because the high magnitude byte needs its own sign bit.
#guard int64 [0,0,0,0,0,0,0,0x80,0x80] == some (-(2^63))
#guard int64 [0,0,0,0,0,0,0,0x80,0] == none
#guard encodeWord (2^63) == [0,0,0,0,0,0,0,0x80,0x80]
#guard int64 [0x80] == some 0
#guard timelockAmount [0x80] == none
#guard timelockAmount [0,0,0,0,0,0] == none

private def context : Context :=
  ⟨id, id, id, fun _ _ _ _ => false, fun _ _ => none, 0, 0, 2⟩

private def locked (op : UInt8) (n : Nat) (l s : UInt32) (version : Int := 2) : Bool :=
  (policy {context with lockTime := l, sequence := s, version} ⟨[],0,[]⟩ 0 0
    [op,0] {registers := fun _ => encode (Int.ofNat n)}).isSome

#guard locked 0x11 499999999 499999999 0 && !(locked 0x11 0 500000000 0)
#guard locked 0x1c 500000000 500000000 0 && !(locked 0x1c 499999999 500000000 0)
#guard !(locked 0x1c 500000000 500000000 0xffffffff)
#guard locked 0x12 65535 0 65535 && !(locked 0x12 65536 0 65535)
#guard !(locked 0x12 0 0 (2^31)) && !(locked 0x12 0 0 (2^22))
#guard locked 0x1d 7 0 (2^22 + 7) && !(locked 0x1d 8 0 (2^22 + 7))
#guard !(locked 0x12 0 0 0 1) && locked 0x12 0 0 0 (-1)

-- Writing both halves to the result stack leaves the low word on top.
#guard ((policy context ⟨[],0,[]⟩ 0 15 [0x20,15,0,0]
  {registers := fun _ => [0x81], work := 1}).map Machine.stack) == some [[1],[0x82]]

private def digest (operand : UInt8) (source : Bytes := []) : Option Bytes := do
  let ctx := {context with sighash := fun pos flag => some (pos.toUInt8 :: flag :: List.replicate 30 0)}
  let st ← base ctx 37 none 0xd0 [operand] {work := 25, registers := fun _ => source}
  return (st.registers 0).take 2

#guard digest 0 == some [255, 0]
#guard digest 0xc1 == some [37, 0x81]
#guard digest 0x50 [3] == some [37, 3]
#guard digest 0x1e [0x83] == some [255, 0x83]
#guard digest 0x10 [] == none
#guard digest 0x10 [0, 1] == none
#guard digest 0x10 [0x40] == none
#guard digest 0x1f == none
#guard evalLeaf context [0xb0,0x1b] [] 0 == some .marker

end RegScript.VM
