import WalkHeaderParser

/-! The first byte selects an optional contribution. The initial store
  supplies UINT32_MAX, which no allowed contribution can equal. -/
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
variable {caller : Registers} {total : Nat}
variable {batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {take cost : Nat} {plan : NanoBase.DirectorySpans.Plan}
variable {hdr : Compute.Header} {banks : List ReleaseDirectory.Bank} {used : Nat}
variable {implicitBank : Bool} {banksLeft offset cap codeWord cursor : Nat}
variable {workspace : Nat}
variable {action : Bool ⊕ ReleaseControl.Directory}
variable {piece : LayoutRead} {amount : Option Nat} {h : Nat}

def firstByteRegs (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 10 n) 11 (op.plus 0 (2^64-1))) 12 (op.left n 56)

def declaredRegs (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 10 (op.signed 32 n)) 11 4001792) 11 (op.plus 4001792 (2^64-1792))

structure DeclarationCode (code : List Insn) (site : Nat) : Prop where
  tag : ∀ op w, runSegment code op 5 (site-320) w =
    .read 1 (op.plus (w 20) 832) fun n =>
    let t := firstByteRegs op w n
    .write 4 (op.plus (w 2) 32) (op.low (t 11)) <|
    if op.signedKey (t 12) ≥ op.signedKey 0 then .tail (address (site-303)) t
    else .tail (address (site-315)) t
  limit : ∀ op w, runSegment code op 4 (site-308) w =
    .read 4 (op.plus (w 2) 32) fun n =>
    let t := declaredRegs op w n
    if t 11 < t 10 then .tail (address (site+135)) t else .tail (address (site-304)) t
  reload : ∀ op w, runSegment code op 1 (site-304) w =
    .read 1 (op.plus (w 20) 832) fun n => .tail (address (site-303)) (put w 10 n)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
