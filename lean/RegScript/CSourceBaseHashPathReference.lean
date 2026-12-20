import RegScript.CSourceBaseHashPathInput
import RegScript.CSourceBaseHashPathRounds

namespace RegScript.CSource.HashExec.PathBody
open VM MixedExec PolicyExec

def leafHash (ctx : Context) (pre : Bytes) (width n index : Nat) (leaf : Bool) (bs : Bytes) :=
  if leaf then hashN ctx n (pre ++ bigEndian 0 width ++ bigEndian index width ++ bs) else some bs

def finishVM (ctx : Context) (vm : Machine) (dst : Nat) (pre sibs : Bytes)
    (width n index d : Nat) (leaf : Bool) (bs : Bytes) := do
  let initial ← leafHash ctx pre width n index leaf bs
  let root ← PathRounds.run ctx pre width n 0 index d sibs initial
  vm.write dst root

def reference (abi : Charge.SizeABI) (ctx : Context) (vm : Machine) (ord : Option Nat) (dst : Nat)
    (pre : Bytes) (index : UInt64) (mode packed sel : UInt8) := do
  let width := counterWidth packed
  let n := nodeSize packed
  let d := PathInput.depth mode
  let f := PathInput.leaf mode
  guard (PathInput.indexFits index width)
  let (bs,stream) ← PathInput.selectNode vm ord sel n
  guard (bs.length == n)
  guard (d*n ≤ stream.length)
  let parent := pre.length + 2*width + 2*n
  guard (parent ≤ HashPath.rules.input.capacity)
  let paid ← vm.debit (PathInput.cost abi parent n d f)
  finishVM ctx {paid with stream := stream.drop (d*n)} dst pre (stream.take (d*n)) width n index.toNat d (f != 0) bs

end RegScript.CSource.HashExec.PathBody
