import Link.Image
import RegScript.RV.Transfer

/-! When the logical distance is shorter than the fragment, the
    first memcpy seeds the destination for the doubling loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def seedArgs (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 20) 0)) 11 (op.plus (w 21) 0)
  put t 12 (op.plus (w 22) 0)

def growArgs (op : Alu) (w : Registers) :=
  let a := op.left (w 22) 32
  let b := op.right a 32
  let t := put (put (put w 10 a) 10 b) 10 (op.plus (w 20) b)
  put (put t 11 (op.plus (w 20) 0)) 12 (op.plus (w 21) 0)

structure GrowCode (code : List Insn) (start : Nat) : Prop where
  limit : ∀ op w, runSegment code op 2 (start+129) w =
    let r := put w 22 (op.plus (w 9) 0)
    if w 9 < w 8 then .tail (address (start+132)) r else .tail (address (start+131)) r
  full : ∀ op w, runSegment code op 1 (start+131) w =
    .tail (address (start+132)) (put w 22 (op.plus (w 8) 0))
  seed : ∀ op w, runSegment code op 3 (start+132) w =
    .tail (address (start+135)) (seedArgs op w)
  seedCall : Replay.callTarget code (start+135) = some (address 49152)
  overlap : ∀ op w, runSegment code op 1 (start+137) w =
    if w 9 < w 8 then .tail (address (start+148)) w else .tail (address (start+138)) w
  done : ∀ op w, runSegment code op 1 (start+138) w = .tail (address (start+194)) w
  grow : ∀ op w, runSegment code op 5 (start+139) w =
    .tail (address (start+144)) (growArgs op w)
  growCall : Replay.callTarget code (start+144) = some (address 49152)
  advance : ∀ op w, runSegment code op 2 (start+146) w =
    let t := put w 22 (op.addWord (w 21) (w 22))
    if t 22 ≥ w 8 then .tail (address (start+194)) t else .tail (address (start+148)) t
  remainder : ∀ op w, runSegment code op 3 (start+148) w =
    let t := put (put w 10 (op.subWord (w 8) (w 22))) 21 (op.addWord (w 22) 0)
    if t 21 < t 10 then .tail (address (start+139)) t else .tail (address (start+151)) t
  short : ∀ op w, runSegment code op 2 (start+151) w =
    .tail (address (start+139)) (put w 21 (op.plus (w 10) 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
