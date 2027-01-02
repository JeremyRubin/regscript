import RegScript.Nano.Raw.ActivePlan
import RegScript.Nano.Raw.Packed

namespace RegScript.NanoBase.RawSpend.Active.Checks
open PooledEntry Extensions.TxGet

private def paid (cost dispatches : UInt32) (calls blocks : UInt32 := 0) : Observation :=
  ⟨true, 100-cost, ⟨cost,100-cost,dispatches,calls,blocks⟩⟩

private def reject : Observation := ⟨false, 0, {}⟩

/-- Test the scalar frame and the packed walk against literal receipts.
In particular a preflight marker cannot hide an unexecuted opcode. -/
private def check (code stream : Bytes) (expected : Observation)
    (path : Option AuthenticatedPath := none) (annex : Option Bytes := none)
    (item : Bytes := code) (control : Bytes := [0xdb]) (ticks : UInt32 := 100)
    (decode : ReleaseHost.Decoder := fun _ _ => none) : Bool :=
  let script := [0x52,0x20] ++ Candidate.tapLeaf code
  let tx : Host.Tx := ⟨2,0,[⟨Vector.replicate 32 0,0,⟨100,script⟩,1⟩],[⟨90,[1]⟩]⟩
  let paths : ReleaseHost.Paths tx := fun _ => path
  let pins := encode tx 0 paths item control annex ticks
  let e := specialize decode stream.length pins
  let out := FinalReceipt.decode (Symbolic.ReceiptBody.execute e stream.toArray.toVector)
  out == expected &&
    Packed.verify decode tx 0 ([stream,item,control] ++ annex.toList) paths ticks == expected

-- TXGET VERSION reaches VERIFY. An unassigned field skips it and the stream check.
#guard check [0,0xb0,0x30,0,0x52,0x20] [] reject
#guard check [0,0xb0,0x30,15,0x52,0x20] [0] (paid 1 0)
#guard check [0,0xb0,0x30,5,0xc0,0x11] [] (paid 4 2) (annex := some [0x50])

-- Subtract TX_FEE from SPENDING_TOTAL and check the sole output.
private def totals : Bytes := [0,0xb0,0x30,13,0xb1,0x30,14,0x82,0,0x21,0xb3,0x30,11,0x10,0xc2,3]
#guard check totals [] (paid 8 5)
#guard check totals [] reject (ticks := 7)

-- Unframed scalar JOIN is a direct copy. Retired secondary opcodes
-- end preflight without reading the original operands.
#guard check [0,0x60,1,0x21] [] (paid 2 1)
#guard check [0,0xb0,0x15] [0] (paid 1 0)
#guard check [0,0xb0,0x02] [0] (paid 1 0)

-- A full-group marker needs both bytes to bypass the witness check.
-- Invalid low bits reject only on an executed path.
#guard check [0,0x80,0xf8] [0] reject
#guard check [0,0x80,0xf8,0x20] [0] (paid 1 0)
#guard check [0,0x80,0x52,0x11] [] reject
#guard check [0,0x53,0x11,0,3,0x80,0x52,0x11] [] (paid 2 1)

-- Only the selected arm can charge the SHA256STREAM instruction.
private def conditional : Bytes := [0,0,8,0x53,0,3,0,0x11,0x20,0x10]
#guard check conditional [1,0,0,0,0,0,0,0] (paid 9 3 1 1)
#guard check conditional [0,0,0,0,0,0,0,0] (paid 4 2)

-- Varying only the indexed start wire changes all three cost counters.
private def directChain : Bytes := [0,0,1,0x50,0,6,0xe1,0xff,0x31,1,0,0]
#guard check directChain [0,0x42] (paid 9 3 1 1)
#guard check directChain [1,0x42] (paid 8 3)
#guard check directChain [2,0x42] reject
#guard check directChain [0,0x42] reject (ticks := 8)

private def framed : Bytes :=
  [0,0x20,0xff,16,1,1,0x12,0,0xc2,0,1,0x63,0x81,1,0x14,0,2,0,3,0xc2,4]
#guard check framed [0x42] (paid 26 6 2 0)

private def rootOnly : Bytes :=
  [1,32,128,1,0xb0,0x30,6,0x10,0xcf,0,0x10,0xb2,0x32,0,0,0x10,0xc2,0,0x5f,0x80]
#guard check rootOnly [] (paid 15 5) (some ⟨Vector.replicate 32 2, [], by simp, by decide⟩)
#guard check rootOnly [] reject

-- Reject a mismatched raw item, an incomplete sibling, and a bad annex.
-- A decoded item must also match the spent commitment.
#guard check [0] [] reject (item := [1])
#guard check [0] [] reject (control := [0xdb,0])
#guard check [0] [] reject (annex := some [0x51])
#guard check [0] [] (paid 1 0) (item := [1]) (decode := fun _ _ => some [0])
#guard check [0] [] reject (item := [1]) (decode := fun _ _ => some [2])

end RegScript.NanoBase.RawSpend.Active.Checks
