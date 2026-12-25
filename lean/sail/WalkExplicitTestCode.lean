import WalkExplicitRead

/-! Reject a zero capacity first. For a nonempty bank the high
  twenty bits request cursor slots and the low twelve select its layout. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {raw cap cursors width stride count : Nat}

def capPtr (op : Alu) (w : Registers) :=
  let t := put (put w 10 16384) 10 (op.plus 16384 2008)
  put t 10 (op.plus (w 2) (op.plus 16384 2008))

def cursorRegs (op : Alu) (w : Registers) (raw count : Nat) :=
  let t := put (put w 11 (op.signed 32 raw)) 10 count
  let t := put t 19 (op.shift (t 11) 12)
  let t := put t 11 (op.left (t 11) 52)
  let t := put t 11 (op.right (t 11) 52)
  put t 12 (op.subWord (w 24) count)

def fillRegs (op : Alu) (w : Registers) :=
  let t := put w 10 (op.plus (w 22) (w 10))
  put (put t 11 (op.plus (w 18) 0)) 12 (op.plus (w 19) 0)

structure BankTest (code : List Insn) (site : Nat) : Prop where
  capacity : ∀ op w, runSegment code op 5 (site-243) w =
    .read 4 (op.plus (capPtr op w 10) 0) fun cap =>
    let t := put (capPtr op w) 10 (op.signed 32 cap)
    if t 10 = 0 then .tail (address (site+135)) t else .tail (address (site-238)) t
  cursors : ∀ op w, runSegment code op 8 (site-238) w =
    .read 4 (op.plus (w 20) 832) fun raw =>
    .read 4 (op.plus (w 20) 8) fun count =>
    let t := cursorRegs op w raw count
    .write 4 (op.plus (w 20) 832) (op.low (t 11)) <|
    if t 12 < t 19 then .tail (address (site+135)) t else .tail (address (site-230)) t
  args : ∀ op w, runSegment code op 5 (site-230) w =
    runSegment code op 2 (site-227) (fillRegs op w)
  call : Replay.callTarget code (site-227) = some (address 49153)
  link : site-227+2 = site-225

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
