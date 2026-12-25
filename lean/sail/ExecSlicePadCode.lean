import ExecSliceFrame
import Link.Memory

/-! Clear the padding, then branch to the bit loop or copy the
  requested byte span. An empty byte span skips the pointer load. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

namespace PadCode

def fillArgs (op : Alu) (w : Registers) :=
  put (put (put w 10 (op.plus (w 2) 0)) 11 (op.plus 0 0)) 12 (op.plus (w 20) 0)

def copyArgs (op : Alu) (w : Registers) (p : Nat) :=
  let t := put (put w 11 p) 10 (op.plus (w 2) 0)
  let t := put t 10 (op.plus (t 10) (t 20))
  let t := put t 11 (op.plus (t 11) (t 21))
  put t 12 (op.plus (t 18) 0)

end PadCode

open PadCode in
structure PadCode (code : List Insn) (slice : Nat) : Prop where
  fill : ∀ op w, runSegment code op 3 (slice+172) w =
    .tail (address (slice+175)) (fillArgs op w)
  memset : Replay.callTarget code (slice+175) = some (address 49153)
  mode : ∀ w, runSegment code rv 1 (slice+177) w =
    if w 22 = 0 then .tail (address (slice+187)) w else .tail (address (slice+178)) w
  empty : ∀ w, runSegment code rv 1 (slice+178) w =
    if w 18 = 0 then .tail (address (slice+221)) w else .tail (address (slice+179)) w
  copy : ∀ op w, runSegment code op 5 (slice+179) w =
    .read 8 (op.plus (w 2) 256) fun p => .tail (address (slice+184)) (copyArgs op w p)
  memcpy : Replay.callTarget code (slice+184) = some (address 49152)
  resume : ∀ w, runSegment code rv 1 (slice+186) w = .tail (address (slice+221)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
