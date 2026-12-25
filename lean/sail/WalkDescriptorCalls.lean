import WalkDescriptorRead

/-! The compiler peeled the first descriptor. Both copies use the same
  four reader call sequences with different relative instruction sites. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

inductive FieldPart where
  | header | extension | low | high
  deriving DecidableEq

namespace FieldPart

def offset : FieldPart → Nat
  | header => 10560
  | extension => 18392
  | low => 10088
  | high => 8

def width (p : FieldPart) := if p = header then 4 else 1

def parse : FieldPart → ReleaseDirectory.Read
  | header => RegScript.Header.readU32
  | _ => ReleaseDirectory.octet

def entry (p : FieldPart) (site : Nat) (first : Bool) : Nat :=
  match p with
  | header => if first then site-140 else site+75
  | extension => if first then site-122 else site+91
  | low => if first then site-103 else site+109
  | high => if first then site-94 else site+118

def steps (p : FieldPart) := if p = high then 6 else 8

def call (p : FieldPart) (site : Nat) (first : Bool) :=
  p.entry site first + (p.steps-2)

def resume (p : FieldPart) (site : Nat) (first : Bool) : Nat :=
  match p with
  | header => if first then site-131 else site+84
  | extension => if first then site-113 else site+100
  | low => if first then site-94 else site+118
  | high => if first then site-87 else site+125

def delta (op : Alu) : FieldPart → Nat
  | header => op.plus 12288 (2^64-1728)
  | extension => op.plus 16384 2008
  | low => op.plus 8192 1896
  | high => 8

def setup (p : FieldPart) (op : Alu) (w : Registers) :=
  let t := put (put (put w 10 8192) 10 (readerOffset op)) 10 (op.plus (w 2) (readerOffset op))
  let u := match p with
    | header => put (put t 11 12288) 11 (p.delta op)
    | extension => put (put t 11 16384) 11 (p.delta op)
    | low => put (put t 11 8192) 11 (p.delta op)
    | high => t
  put u 11 (op.plus (w 2) (p.delta op))

def target (p : FieldPart) (word byte : Nat) := if p = header then word else byte

end FieldPart

structure FieldCalls (code : List Insn) (site word byte : Nat) : Prop where
  setup : ∀ (p : FieldPart) first op w, runSegment code op p.steps (p.entry site first) w =
    runSegment code op 2 (p.call site first) (p.setup op w)
  call : ∀ (p : FieldPart) first, Replay.callTarget code (p.call site first) =
    some (address (p.target word byte))
  check : ∀ (p : FieldPart) first w, runSegment code rv 1 (p.call site first+2) w =
    if w 10 = 0 then .tail (address (site+135)) w else .tail (address (p.resume site first)) w

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
