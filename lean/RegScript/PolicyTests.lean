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

private def scalarSite (v : Bytes) : Option Nat :=
  (policy context ⟨[],0,[]⟩ 0 0 [0x1b,3] { registers := fun _ => v }).map Machine.site

example (a b c d : UInt8) : scalarSite [a,b,c,d] =
    some (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) := by
  change some (unsigned [a,b,c,d]) = _
  simp [unsigned]

#guard scalarSite [] == some 0 && scalarSite [0xfe] == some 254
#guard scalarSite [255,255,255,255] == some 0xffffffff
#guard scalarSite [0,0,0,0,0] == none

private def loopBytes (count : UInt8) (body : Bytes) : Bytes :=
  [0x50, count - 1, UInt8.ofNat body.length] ++ body

private def ifBytes (cond : UInt8) (yes no : Bytes) : Bytes :=
  [0xb0,0x14,cond,UInt8.ofNat yes.length,UInt8.ofNat no.length] ++ yes ++ no

private def compareSelf : Bytes := [0xc0,0]
private def saveSite : Bytes := [0xb0,0x1b,0xfe,3]

private def runSites (wire : Bytes) (work : Nat) : Option (Nat × Bytes × Nat) := do
  let .program code := Wire.scan wire | none
  let st ← execCode context (.start wire code) code {work}
  return (st.site, st.registers 3, st.work)

-- Two outer iterations, each with ten slots. The IF takes four slots
-- including its unused false arm. The final inner iteration saves slot 19.
private def nestedSites : Bytes :=
  loopBytes 2 (ifBytes 0x11 compareSelf (compareSelf ++ compareSelf) ++
    loopBytes 3 (compareSelf ++ saveSite))

#guard runSites nestedSites 42 == some (19, [0,0,0,19], 0)
#guard runSites nestedSites 41 == none

-- Build a skipped arm of width 255^4 + 4*255^3 + 6*255^2 + 3*255 + n.
-- The IF adds one slot. The next instruction can select fffffffe only.
private def boundarySite (n : UInt8) : Bytes :=
  let body := loopBytes 255 compareSelf ++ loopBytes 4 compareSelf
  let body := loopBytes 255 body ++ loopBytes 6 compareSelf
  let body := loopBytes 255 body ++ loopBytes 3 compareSelf
  ifBytes 0x20 (loopBytes 255 body ++ loopBytes n compareSelf) [] ++ saveSite

#guard (runSites (boundarySite 253) 100).map (fun (site, reg, _) => (site, reg)) ==
  some (0xfffffffe, [255,255,255,254])
#guard runSites (boundarySite 254) 100 == none
#guard runSites (boundarySite 255) 100 == none

-- The saved register byte is data. Execution checks the destination.
#guard evalLeaf context (ifBytes 0x20 [0xb0,0x1b,0xfe,0xf0] []) [] 1 == some (.normal 0)
#guard evalLeaf context [0xb0,0x1b,0xfe,15] [] 100 == none

end RegScript.VM
