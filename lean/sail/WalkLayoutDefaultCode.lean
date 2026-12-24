import WalkLayoutExit

/-! When no banks were declared the machine initializes one stack bank.
  Its lengths point past the named register lengths in the workspace. -/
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

def defaultRegs (op : Alu) (w : Registers) (workspace : Nat) :=
  let t := put (put (put w 10 (op.plus 0 1)) 11 workspace) 12 (op.plus 0 125)
  let t := put (put t 13 520192) 13 (op.plus 520192 (2^64-192))
  let t := put t 11 (op.plus workspace 2046)
  let t := put (put t 10 (op.plus 0 65)) 12 (op.left (op.plus 0 125) 35)
  let t := put t 10 (op.left (op.plus 0 65) 35)
  put t 10 (op.plus (op.left (op.plus 0 65) 35) 520)

structure ImplicitBank (code : List Insn) (site : Nat) : Prop where
  setup : ∀ op w, runSegment code op 16 (site-164) w =
    .read 8 (op.plus (w 8) 0) fun workspace =>
    let t := defaultRegs op w workspace
    .write 4 (op.plus (w 20) (2^64-4)) (op.low (op.plus 0 1)) <|
    .write 4 (op.plus (w 20) 4) (op.low (t 13)) <|
    .write 8 (op.plus (w 20) 16) (t 11) <|
    .write 8 (op.plus (w 20) (2^64-1544)) (t 12) <|
    .write 8 (op.plus (w 20) (2^64-1536)) 0 <|
    .write 8 (op.plus (w 20) (2^64-1528)) (t 10) <|
    .tail (address (site-148)) t

def defaultBankRAM (v : Registers) (m : RAM) (workspace : Nat) :=
  let a := storeLE m 4 (v 2+9724) 1
  let a := storeLE a 4 (v 2+9732) 520000
  let a := storeLE a 8 (v 2+9744) (workspace+2046)
  let a := storeLE a 8 (poolBase v) (1000*2^32)
  let a := storeLE a 8 (poolBase v+8) 0
  storeLE a 8 (poolBase v+16) (520*2^32+520)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
