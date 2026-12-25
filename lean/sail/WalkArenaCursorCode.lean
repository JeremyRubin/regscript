import WalkArenaStorage

/-! Cursor ages occupy four bytes each in the workspace order array.
  The zero-count branch skips the external fill. Both branches write
  the arena pointer before loading the main span. -/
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

structure CursorCode (code : List Insn) (site : Nat) : Prop where
  ages : ∀ op w, runSegment code op 3 (site+179) w =
    let t := put w 10 (op.plus (w 19) 16)
    .write 8 (op.plus (w 20) 24) (t 10) <|
    if w 18 = 0 then .tail (address (site+186)) t else .tail (address (site+182)) t
  setup : ∀ op w, runSegment code op 4 (site+182) w =
    runSegment code op 2 (site+184) (put (put w 12 (op.left (w 18) 2)) 11 (op.plus 0 0))
  call : Replay.callTarget code (site+184) = some (address 49153)
  storage : ∀ op w, runSegment code op 1 (site+186) w =
    .write 8 (op.plus (w 20) 40) (w 22) (.tail (address (site+187)) w)

def agesRAM (v : Registers) (m : RAM) (workspace : Nat) :=
  storeLE m 8 (v 2+9752) (workspace+16)

def clearedAges (v : Registers) (m : RAM) (workspace count : Nat) :=
  Link.fillBytes (agesRAM v m workspace) (workspace+16) 0 (4*count)

def storageRAM (v : Registers) (m : RAM) (workspace count storage : Nat) :=
  storeLE (clearedAges v m workspace count) 8 (v 2+9768) storage

theorem clearedAges.empty : clearedAges v m workspace 0 = agesRAM v m workspace := by
  funext k
  exact if_neg (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
