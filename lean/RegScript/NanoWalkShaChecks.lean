import RegScript.Nano.Walk.Sha

namespace RegScript.NanoBase.WalkSha.Checks
open ControlBranch

private abbrev Input := 100*8
private abbrev Total := Input+WalkSha.width
private def src := Product.left Input WalkSha.width
private def work := Product.right Input WalkSha.width
private def wire (pos : Nat) (bit : Fin 8) : Source Input :=
  .pin ⟨8*(pos%100)+bit.val,by have := bit.isLt; unfold Input; omega⟩

private def test (msg : Bytes) : Bool := Id.run do
  let f := src.put (fun _ => true) (fun i => (msg[i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8))
  let some v := evalVector (digest src wire msg.length work) (Vector.ofFn f) | return false
  let done_ := work.get (readVector v)
  let decoded := List.ofFn fun b : Fin 32 => (⟨CandidateProbe.bits (fun i => (digestPin b.val i).read done_)⟩ : UInt8)
  return decoded == Hash.sha256 msg

-- A reused compressor must emit a second padding block at 56 bytes and
-- preserve its chaining word across both data and padding blocks.
#guard test []
#guard test [0x61,0x62,0x63]
#guard test ((List.range 55).map Nat.toUInt8) && test ((List.range 56).map Nat.toUInt8)
#guard test ((List.range 64).map Nat.toUInt8) && test ((List.range 95).map Nat.toUInt8)

end RegScript.NanoBase.WalkSha.Checks
