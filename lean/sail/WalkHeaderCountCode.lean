import WalkHeaderDeclarationCode

/-! Compact counts share one byte. The extended form must contain a
  count above seven or the otherwise reserved pair of sevens. -/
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

def countChoice (op : Alu) (w : Registers) :=
  put (put w 18 (op.mask (w 10) 127)) 10 (op.plus 0 62)

def compactCounts (op : Alu) (w : Registers) :=
  put (put w 10 (op.mask (w 18) 7)) 18 (op.right (w 18) 3)

def wideCounts (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (extBase op w) 11 n
  put (put t 10 (op.plus (w 18) (2^64-63))) 12 (op.plus 0 7)

def sevenPair (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus 0 7)) 10 (op.plus 0 7)

structure HeaderCountCode (code : List Insn) (site : Nat) : Prop where
  select : ∀ op w, runSegment code op 3 (site-303) w =
    let t := countChoice op w
    if t 10 < t 18 then .tail (address (site-189)) t else .tail (address (site-300)) t
  compact : ∀ op w, runSegment code op 4 (site-300) w =
    let t := compactCounts op w
    .write 4 (op.plus (w 2) 24) (op.low (t 10)) <|
    .write 4 (op.plus (w 2) 28) (op.low (t 18)) <|
    .tail (address (site-296)) t
  wide : ∀ op w, runSegment code op 9 (site-180) w =
    .read 1 (op.plus (extBase op w 10) 0) fun n =>
    let t := wideCounts op w n
    .write 4 (op.plus (w 2) 24) (op.low (t 10)) <|
    .write 4 (op.plus (w 2) 28) (op.low (t 11)) <|
    if t 12 < t 10 then .tail (address (site-145)) t else .tail (address (site-171)) t
  routines : ∀ w, runSegment code rv 1 (site-171) w =
    if w 12 < w 11 then .tail (address (site-145)) w else .tail (address (site-170)) w
  banks : ∀ op w, runSegment code op 2 (site-170) w =
    let t := put w 18 (op.plus 0 7)
    if w 10 ≠ t 18 then .tail (address (site+135)) t else .tail (address (site-168)) t
  pair : ∀ op w, runSegment code op 3 (site-168) w =
    let t := sevenPair op w
    if w 11 = t 12 then .tail (address (site-296)) t else .tail (address (site-165)) t
  fail : ∀ w, runSegment code rv 1 (site-165) w = .tail (address (site+135)) w
  accept : ∀ op w, runSegment code op 2 (site-145) w =
    .tail (address (site-296)) (put w 18 (op.plus (w 11) 0))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
