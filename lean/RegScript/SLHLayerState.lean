import RegScript.SLHWire
import RegScript.SLHSpec

namespace RegScript.SLH
open VM SLH128s

/-- The fields crossing a WOTS+ key or an XMSS layer boundary. The cursor
is measured in sixteen-byte elements of the original signature. -/
structure LayerState (pad publicRoot sig : Bytes) (first tree leaf : Nat) (node : Bytes)
    (s : Machine) : Prop where
  pad : s.registers 2 = pad
  root : s.registers 5 = publicRoot
  tree : s.registers 9 = bigEndian tree 8
  leaf : s.registers 10 = bigEndian leaf 4
  node : s.registers 13 = node
  stack : s.stack = []
  alt : s.alt = []
  stream : s.stream = sig.drop (16 * first)

/-- The seven-instruction prefix computes the WOTS+ key and consumes
exactly its 35 elements, preserving the XMSS address and public root. -/
def WotsPrefix (ctx : Context) : Prop :=
  ∀ (frame : ExecFrame) (i tree leaf : Nat) (pad publicRoot sig node : Bytes) (s t : Machine),
    i < 7 → tree < 2^54 → leaf < 512 → pad.length = 64 → sig.length = 7856 → node.length = 16 →
    LayerState pad publicRoot sig (183+i*44) tree leaf node s →
    execCode {ctx with sha256 := Hash.sha256} (frame.enter i) (layerBody.take 7) s = some t →
    LayerState pad publicRoot sig (183+i*44+35) tree leaf
      (wotsPk pad node sig i tree leaf (183+i*44)) t

end RegScript.SLH
