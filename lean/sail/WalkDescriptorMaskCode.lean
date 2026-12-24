import WalkDescriptorExtension

/-! Both explicit mask paths reject a negative signed high byte. They
  allow the full mask and reject shorter contiguous prefixes. -/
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

def maskJoinPC (site : Nat) (first : Bool) := if first then site-85 else site+127
def maskTestPC (site : Nat) (first : Bool) := if first then site-78 else site+132

def joinedMask (op : Alu) (w : Registers) (lo : Nat) :=
  let low := op.mask (w 10) 255
  let high := op.left low 8
  put (put (put (put w 11 lo) 10 low) 10 high) 10 (op.join high lo)

def joinedRegs (op : Alu) (first : Bool) (w : Registers) (lo : Nat) :=
  let t := joinedMask op w lo
  if first then put (put t 11 32768) 11 (op.plus 32768 (2^64-1)) else t

def testedMask (op : Alu) (w : Registers) :=
  let next := op.plus (w 10) 1
  put (put w 11 next) 11 (op.mask next (w 10))

structure MaskCode (code : List Insn) (site : Nat) : Prop where
  high : ∀ first op w, runSegment code op 2 (FieldPart.high.resume site first) w =
    .read 1 (op.plus (w 2) 8) fun hi =>
    let t := put w 10 (op.signed 8 hi)
    if op.signedKey (t 10) < op.signedKey 0 then .tail (address (site+135)) t
    else .tail (address (maskJoinPC site first)) t
  join : ∀ first op w, runSegment code op (if first then 7 else 5) (maskJoinPC site first) w =
    .read 1 (op.plus (w 20) 360) fun lo =>
    let t := joinedRegs op first w lo
    if t 10 = t (if first then 11 else 23) then .tail (address (maskPC site first)) t
    else .tail (address (maskTestPC site first)) t
  test : ∀ first op w, runSegment code op 3 (maskTestPC site first) w =
    let t := testedMask op w
    if t 11 ≠ 0 then .tail (address (maskPC site first)) t
    else .tail (address (if first then site-75 else site+135)) t
  fail : ∀ w, runSegment code rv 1 (site-75) w = .tail (address (site+135)) w

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
