import ZstdPC
import Zstd.Sequence.DistanceCode
import RegScript.RV.Transfer

/-! The linked selector can elide the paged helpers when both
    sequences of bytes and the entire match source use this page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Route

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


def lengths (op : Alu) (w : Registers) :=
  let n := op.addWord (w 10) (w 22)
  let t := put (put w 11 n) 12 (op.addWord n (w 21))
  put (put t 13 (op.plus 0 1)) 13 (op.left (op.plus 0 1) 11)

def litArgs (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus (w 2) 96)) 10 (op.plus (w 18) 0)
  put (put t 11 (op.plus (w 8) 0)) 13 (op.plus (w 22) 0)

def matchArgs (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 23) 0)
  put t 12 (op.plus (w 21) 0)

structure Code (code : List Insn) (start : Nat) : Prop where
  offset : ∀ op w, runSegment code op 2 (start+1185) w =
    let t := put w 10 (op.mask (w 10) 2047)
    if t 10 = 0 then .tail (address (start+1195)) t else .tail (address (start+1187)) t
  room : ∀ op w, runSegment code op 5 (start+1187) w =
    let t := lengths op w
    if t 13 < t 12 then .tail (address (start+1195)) t else .tail (address (start+1192)) t
  source : ∀ op w, runSegment code op 1 (start+1192) w =
    if w 11 < w 23 then .tail (address (start+1195)) w else .tail (address (start+1193)) w
  current : ∀ op w, runSegment code op 2 (start+1193) w =
    .tail (address (start+1212)) (put w 12 (op.plus 0 152))
  check : ∀ op w, runSegment code op 2 (start+1212) w =
    let t := put w 13 (op.addWord (w 23) (2^64-1))
    if t 13 ≥ w 11 then .tail (address (start+502)) t else .tail (address (start+1214)) t
  needed : ∀ op w, runSegment code op 1 (start+1195) w =
    if w 22 = 0 then .tail (address (start+1203)) w else .tail (address (start+1196)) w
  literals : ∀ op w, runSegment code op 4 (start+1196) w =
    .tail (address (start+1200)) (litArgs op w)
  emit : Replay.callTarget code (start+1200) = some (address ZstdPC.emit)
  afterLiterals : ∀ op w, runSegment code op 1 (start+1202) w =
    if w 10 = 0 then .tail (address (start+502)) w else .tail (address (start+1203)) w
  copy : ∀ op w, runSegment code op 3 (start+1203) w =
    .tail (address (start+1206)) (matchArgs op w)
  paged : Replay.callTarget code (start+1206) = some (address ZstdPC.copy)
  afterMatch : ∀ op w, runSegment code op 1 (start+1208) w =
    if w 10 ≠ 0 then .tail (address (start+954)) w else .tail (address (start+1209)) w
  failure : ∀ op w, runSegment code op 1 (start+1209) w = .tail (address (start+502)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Route
