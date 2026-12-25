import WalkLayoutDecision

/-! Five inlined calls parse the header and bank table. Use the same
  field reader setup where the compiler uses the same destinations. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

inductive LayoutRead where
  | tag | contribution | routines | bank | capacity
  deriving DecidableEq

namespace LayoutRead

def distance : LayoutRead → Nat
  | tag => 329
  | contribution => 315
  | routines => 189
  | bank => 261
  | capacity => 252

def useWord : LayoutRead → Bool
  | tag | routines => false
  | contribution | bank | capacity => true

def steps : LayoutRead → Nat
  | contribution => 6
  | _ => 8

def offset : LayoutRead → Nat
  | tag | bank => 10560
  | routines | capacity => 18392
  | contribution => 32

def width (p : LayoutRead) := if p.useWord then 4 else 1

def parse (p : LayoutRead) : ReleaseDirectory.Read :=
  if p.useWord then RegScript.Header.readU32 else ReleaseDirectory.octet

def target (p : LayoutRead) (word byte : Nat) := if p.useWord then word else byte

def entry (p : LayoutRead) (site : Nat) := site-p.distance

def call (p : LayoutRead) (site : Nat) := p.entry site + (p.steps-2)

def resume (p : LayoutRead) (site : Nat) := site-(p.distance-p.steps-1)

def setup (op : Alu) (w : Registers) : LayoutRead → Registers
  | tag | bank => FieldPart.header.setup op w
  | routines | capacity => FieldPart.extension.setup op w
  | contribution =>
    let t := put w 11 (op.plus (w 2) 32)
    put (put (put t 10 8192) 10 (readerOffset op)) 10 (op.plus (w 2) (readerOffset op))

end LayoutRead

structure LayoutCalls (code : List Insn) (site word byte : Nat) : Prop where
  setup : ∀ (p : LayoutRead) op w, runSegment code op p.steps (p.entry site) w =
    runSegment code op 2 (p.call site) (p.setup op w)
  call : ∀ (p : LayoutRead), Replay.callTarget code (p.call site) = some (address (p.target word byte))
  check : ∀ (p : LayoutRead) w, runSegment code rv 1 (p.call site+2) w =
    if w 10 = 0 then .tail (address (site+135)) w else .tail (address (p.resume site)) w

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
