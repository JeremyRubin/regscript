import WalkDescriptorDecode

/-! The leading iteration recovers the original count. For more rows
  the loop counts down and advances the arity address by one row. -/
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
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}

def unpackCount (op : Alu) (w : Registers) :=
  let wide := op.left (w 18) 32
  put (put (put w 18 wide) 10 (op.plus 0 1)) 19 (op.right wide 32)

def startFields (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 19) (2^64-1))) 21 (op.plus (w 2) 82)
  let t := put (put t 22 (op.plus 0 15)) 23 32768
  put (put t 23 (op.plus 32768 (2^64-1))) 24 (op.plus 0 (2^64-1))

def bumpField (op : Alu) (w : Registers) :=
  put (put w 18 (op.plus (w 18) (2^64-1))) 21 (op.plus (w 21) 32)

def fieldPC (site n : Nat) := if n = 0 then site-66 else site+75

structure DescriptorLoop (code : List Insn) (site : Nat) : Prop where
  count : ∀ op w, runSegment code op 4 (site-70) w =
    let t := unpackCount op w
    if w 21 ≠ op.plus 0 1 then .tail (address (site+62)) t else .tail (address (site-66)) t
  start : ∀ op w, runSegment code op 7 (site+62) w = .tail (address (site+75)) (startFields op w)
  next : ∀ op w, runSegment code op 3 (site+72) w =
    let t := bumpField op w
    if t 18 = 0 then .tail (address (site-66)) t else .tail (address (site+75)) t
  reject : ∀ op w, runSegment code op 1 (site+135) w =
    .tail (address (site+136)) (put w 10 (op.plus 0 0))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
