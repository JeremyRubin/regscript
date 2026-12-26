import WalkDequePreflight

/-! After a complete scan the verifier clears the lengths of all
  fifteen named registers. The subsequent loads decide whether to
  test resident capacity or request a zeroed arena. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

def lengthArgs (op : Alu) (w : Registers) (p : Nat) :=
  let t := put (put w 10 p) 10 (op.plus p 1036)
  put (put t 12 (op.plus 0 30)) 11 (op.plus 0 0)

def arenaArgs (op : Alu) (w : Registers) (p flag size count : Nat) :=
  let t := put (put w 19 p) 10 flag
  put (put (put t 11 size) 18 count) 21 (op.plus p 2047)

structure ArenaStart (code : List Insn) (site : Nat) : Prop where
  lengths : ∀ op w, runSegment code op 6 (site+43) w =
    .read 8 (op.plus (w 8) 0) fun p =>
    runSegment code op 2 (site+47) (lengthArgs op w p)
  clear : Replay.callTarget code (site+47) = some (address 49153)
  fields : ∀ op w, runSegment code op 6 (site+49) w =
    .read 8 (op.plus (w 8) 0) fun p =>
    .read 1 (op.plus (w 20) (2^64-8)) fun flag =>
    .read 4 (op.plus (w 20) 4) fun size =>
    .read 4 (op.plus (w 20) 8) fun count =>
    let t := arenaArgs op w p flag size count
    if flag = 0 then .tail (address (site+154)) t else .tail (address (site+55)) t

def clearLengths (m : RAM) (workspace : Nat) := Link.fillBytes m (workspace+1036) 0 30

def arrayFlag (dir : ReleaseControl.Directory) :=
  (residentBanks dir.banks).any ReleaseDirectory.Bank.array

def storageBytes (dir : ReleaseControl.Directory) := arenaBytes dir.banks dir.bankBytes

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
