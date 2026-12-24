import WalkRoutineScan
import WalkPreflightMain
import RegScript.ReleaseDefinitions

/-! The directory loop compiles into three paths. Row zero always runs
  the scanner. A later row with the same pointer copies both peak
  words from its predecessor. Every other row starts a new scan. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}

structure DirectoryLoop (code : List Insn) (site : Nat) : Prop where
  setup : ∀ op w, runSegment code op 4 (site-31) w =
    .read 4 (op.plus (w 20) 0) fun count =>
      let t := put (put w 10 (op.signed 32 count)) 9 (op.plus (w 2) 24)
      .write 8 (op.plus (w 20) 32) (t 9) <|
        if t 10 = 0 then .tail (address (site+24)) t else .tail (address (site-27)) t
  beginLoop : ∀ op w, runSegment code op 4 (site-27) w =
    let t := put (put (put w 18 (op.plus 0 0)) 19 (op.plus 0 1)) 21 (op.plus 0 3)
    .tail (address (site-18)) t
  index : ∀ op w, runSegment code op 2 (site-18) w =
    let t := put w 22 (op.left (w 18) 5)
    if w 18 = 0 then .tail (address (site-11)) t else .tail (address (site-16)) t
  first : ∀ op w, runSegment code op 1 (site-11) w =
    .read 8 (op.plus (w 2) 24) fun p => .tail (address (site-10)) (put w 10 p)
  compare : ∀ op w, runSegment code op 4 (site-16) w =
    let slot := op.plus (w 9) (w 22)
    .read 8 (op.plus slot (2^64-32)) fun prev =>
    .read 8 (op.plus slot 0) fun cur =>
      let t := put (put (put w 11 slot) 12 prev) 10 cur
      if cur ≠ prev then .tail (address (site-10)) t else .tail (address (site-12)) t
  alias : ∀ w, runSegment code rv 1 (site-12) w = .tail (address (site-23)) w
  copy : ∀ op w, runSegment code op 2 (site-23) w =
    .read 8 (op.plus (w 11) (2^64-16)) fun peak =>
    .write 8 (op.plus (w 11) 16) peak <|
    .tail (address (site-21)) (put w 10 peak)
  length : ∀ op w, runSegment code op 2 (site-10) w =
    let slot := op.plus (w 9) (w 22)
    .read 8 (op.plus slot 8) fun len =>
    .tail (address (site-8)) (put (put w 22 slot) 11 len)
  advance : ∀ op w, runSegment code op 3 (site-21) w =
    .read 4 (op.plus (w 20) 0) fun count =>
      let t := put (put w 10 count) 18 (op.plus (w 18) 1)
      if t 18 ≥ count then .tail (address (site+24)) t else .tail (address (site-18)) t

def row (v : Registers) (i : Nat) := v 2+24+32 * i

structure Row (domain : Nat → Prop) (v : Registers) (m : RAM)
    (i origin : Nat) (body : Nat × List UInt8) : Prop where
  pointer : Cell domain v m 8 (row v i) (origin+body.1)
  length : Cell domain v m 8 (row v i+8) body.2.length
  output : Region domain v 8 (row v i+16)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
