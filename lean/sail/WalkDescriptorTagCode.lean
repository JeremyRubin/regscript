import WalkDescriptorInvoke

/-! Only the peeled iteration tests for a zero length. The shared
  stores set the provisional arity and clear the return mask. -/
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

def descriptorDone (site : Nat) (first : Bool) :=
  if first then site-70 else site+72

def tagPC (site : Nat) (first : Bool) (tag : Nat) :=
  if tag ≠ 15 then descriptorDone site first else FieldPart.extension.entry site first

def tagSizeSlot (op : Alu) (first : Bool) (w : Registers) :=
  if first then op.plus (w 2) 32 else op.plus (w 21) (2^64-18)

def maskSlot (op : Alu) (first : Bool) (w : Registers) :=
  if first then op.plus (w 2) 48 else op.plus (w 21) (2^64-2)

def aritySlot (op : Alu) (first : Bool) (w : Registers) :=
  if first then op.plus (w 2) 50 else op.plus (w 21) 0

def tagStores (op : Alu) (site : Nat) (first : Bool) (w t : Registers)
    (size tag limit : Nat) : Trace :=
  .write 8 (tagSizeSlot op first w) size <|
    .write 2 (maskSlot op first w) (op.half 0) <|
    .write 1 (aritySlot op first w) (op.byte tag) <|
    if tag ≠ limit then .tail (address (descriptorDone site first)) t
    else .tail (address (FieldPart.extension.entry site first)) t

def firstTag (op : Alu) (w : Registers) (n : Nat) :=
  put (put w 11 n) 10 (op.right n 4)

def firstStore (op : Alu) (w : Registers) :=
  put (put w 11 (op.mask (w 11) 15)) 12 (op.plus 0 15)

def nextStore (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 10 n) 11 (op.right n 4)) 10 (op.mask n 15)

structure TagCode (code : List Insn) (site : Nat) : Prop where
  guardSize : ∀ op w, runSegment code op 3 (site-131) w =
    .read 4 (op.plus (w 20) 832) fun n =>
    let t := firstTag op w n
    if t 10 = 0 then .tail (address (site+135)) t else .tail (address (site-128)) t
  firstRow : ∀ op w, runSegment code op 6 (site-128) w =
    tagStores op site true w (firstStore op w) (w 10) (op.mask (w 11) 15) (op.plus 0 15)
  laterRow : ∀ op w, runSegment code op 7 (site+84) w =
    .read 4 (op.plus (w 20) 832) fun n =>
    tagStores op site false w (nextStore op w n) (op.right n 4) (op.mask n 15) (w 22)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
