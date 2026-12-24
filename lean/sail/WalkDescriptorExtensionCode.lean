import WalkDescriptorWrites

/-! Locate the extended arity checks, the shift generating a prefix mask
  and the shared store used for explicit masks as well. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}

def extBase (op : Alu) (w : Registers) :=
  let offset := op.plus 16384 2008
  put (put (put w 10 16384) 10 offset) 10 (op.plus (w 2) offset)

def extLoaded (op : Alu) (first : Bool) (w : Registers) (n : Nat) :=
  let t := extBase op w
  if first then put (put t 11 n) 10 (op.plus 0 15) else put t 10 n

def extReg (first : Bool) : Nat := if first then 11 else 10

def limitReg (first : Bool) : Nat := if first then 10 else 22

def extReady (site : Nat) (first : Bool) := if first then site-107 else site+105

def extArity (op : Alu) (first : Bool) (w : Registers) :=
  op.mask (w (extReg first)) 15

def extCount (op : Alu) (first : Bool) (w : Registers) :=
  op.right (w (extReg first)) 4

def extRegs (op : Alu) (first : Bool) (w : Registers) :=
  let t := put w (if first then 12 else 11) (extArity op first w)
  put t (extReg first) (extCount op first w)

def prefixPC (site : Nat) (first : Bool) := if first then site-74 else site+69

def maskPC (site : Nat) (first : Bool) := if first then site-71 else site+71

def prefixRegs (op : Alu) (first : Bool) (w : Registers) :=
  let left := if first then op.plus 0 (2^64-1) else w 24
  let t := if first then put w 10 left else w
  let mask := op.left left (w (extReg first) % 64)
  put (put t 10 mask) 10 (op.xor mask (2^64-1))

structure ExtensionCode (code : List Insn) (site : Nat) : Prop where
  load : ∀ first op w, runSegment code op (if first then 6 else 5)
      (FieldPart.extension.resume site first) w =
    .read 1 (op.plus (extBase op w 10) 0) fun n =>
    let t := extLoaded op first w n
    if n < t (limitReg first) then .tail (address (site+135)) t
    else .tail (address (extReady site first)) t
  arity : ∀ first op w, runSegment code op 4 (extReady site first) w =
    let t := extRegs op first w
    .write 1 (aritySlot op first w) (op.byte (extArity op first w)) <|
    if extCount op first w ≠ w (limitReg first) then .tail (address (prefixPC site first)) t
    else .tail (address (FieldPart.low.entry site first)) t
  prefixMask : ∀ first op w, runSegment code op (if first then 3 else 2) (prefixPC site first) w =
    .tail (address (maskPC site first)) (prefixRegs op first w)
  store : ∀ first op w, runSegment code op 1 (maskPC site first) w =
    .write 2 (maskSlot op first w) (op.half (w 10))
      (.tail (address (descriptorDone site first)) w)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
