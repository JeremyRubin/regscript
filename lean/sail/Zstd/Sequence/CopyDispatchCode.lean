import Link.Image
import RegScript.RV.Transfer

/-! Direct literal-copy dispatch. An empty run skips both the source
    load and the destination spill. The nonempty paths share these
    stack slots across the calls to memset and memcpy. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def copyEnter (op : Alu) (w : Registers) (base : Nat) :=
  let t := put (put w 12 (op.plus (w 8) (w 12))) 12 base
  let t := put t 10 (op.left (w 10) 32)
  let t := put t 10 (op.right (t 10) 32)
  put (put t 12 (op.plus base (t 10))) 10 (op.left (w 22) 32)

def copyFill (op : Alu) (w : Registers) (src byte size dst : Nat) :=
  let t := put (put (put w 10 src) 11 byte) 12 size
  put (put t 12 (op.right size 32)) 10 dst

structure CopyDispatchCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 8 (start+1214) w =
    .read 8 (op.plus (op.plus (w 8) (w 12)) 0) fun base =>
      let t := copyEnter op w base
      .write 8 (op.plus (w 2) 32) (t 10) <|
      if w 22 = 0 then .tail (address (start+1368)) t else .tail (address (start+1222)) t
  tag : ∀ op w, runSegment code op 3 (start+1222) w =
    .write 8 (op.plus (w 2) 24) (w 12)
    (.read 4 (op.plus (w 2) 104) fun tag =>
      let t := put w 10 (op.signed 32 tag)
      if t 10 = 0 then .tail (address (start+1235)) t else .tail (address (start+1225)) t)
  rle : ∀ op w, runSegment code op 2 (start+1225) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 ≠ t 11 then .tail (address (start+1244)) t else .tail (address (start+1227)) t
  fill : ∀ op w, runSegment code op 5 (start+1227) w =
    .read 8 (op.plus (w 2) 96) fun src =>
    .read 1 (op.plus src 0) fun byte =>
    .read 8 (op.plus (w 2) 32) fun size =>
    .read 8 (op.plus (w 2) 24) fun dst =>
      .tail (address (start+1232)) (copyFill op w src byte size dst)
  memset : Replay.callTarget code (start+1232) = some (address 49153)
  resume : ∀ op w, runSegment code op 1 (start+1234) w =
    .tail (address (start+1365)) w
  raw : ∀ op w, runSegment code op 3 (start+1235) w =
    .read 8 (op.plus (w 2) 96) fun src =>
      let t := put (put w 19 src) 10 (op.plus 0 1)
      if w 22 ≠ t 10 then .tail (address (start+1355)) t else .tail (address (start+1238)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
