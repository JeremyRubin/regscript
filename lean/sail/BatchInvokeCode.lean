import BatchOrder

/-! Linked blocks for the inlined call_deque_routine. All three
  capacity checks precede the first write. The success edge uses
  the status register initialized when the ID was read. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def countRegs (op : Alu) (w : Registers) (pool n count : Nat) :=
  let t := put (put (put w 10 pool) 12 n) 11 (op.signed 32 count)
  put t 13 (op.addWord n 0)

def callLoops (op : Alu) (w : Registers) (peak loops : Nat) :=
  let t := put (put w 11 (op.signed 32 peak)) 13 (op.signed 32 loops)
  put (put t 11 (op.addWord (t 13) (t 11))) 14 (op.plus 0 4)

def callBranches (op : Alu) (w : Registers) (depth peak : Nat) :=
  let t := put (put w 11 (op.signed 32 depth)) 14 (op.signed 32 peak)
  let t := put t 13 (op.subWord (t 13) (t 11))
  put (put t 14 (op.subWord (t 14) (t 13))) 13 (op.plus 0 32)

def callSlot (op : Alu) (w : Registers) (table : Nat) :=
  let t := put (put w 13 table) 14 (op.plus (w 12) 1)
  put t 12 (op.left (w 12) 4)

def callSnapshot (op : Alu) (w : Registers) (data origin len pos : Nat) :=
  let t := put (put w 10 data) 14 origin
  let t := put t 12 (op.plus (t 13) (t 12))
  let t := put (put t 13 len) 15 pos
  put t 10 (op.subWord data origin)

structure InvokeCode (code : List Insn) (l : Site) : Prop where
  count : ∀ op w, runSegment code op 5 (l.start+136) w =
    .read 8 (op.plus (w 9) 344) fun pool =>
    .read 4 (op.plus pool 1848) fun n =>
    .read 4 (op.plus pool 1544) fun count =>
    let t := countRegs op w pool n count
    if t 13 ≥ t 11 then .tail (address l.reject) t else .tail (address (l.start+141)) t
  loops : ∀ op w, runSegment code op 5 (l.start+141) w =
    .read 4 (op.plus (w 26) 16) fun peak =>
    .read 4 (op.plus (w 8) 464) fun loops =>
    let t := callLoops op w peak loops
    if t 14 < t 11 then .tail (address l.reject) t else .tail (address (l.start+146)) t
  branches : ∀ op w, runSegment code op 6 (l.start+146) w =
    .read 4 (op.plus (w 8) 460) fun depth =>
    .read 4 (op.plus (w 26) 20) fun peak =>
    let t := callBranches op w depth peak
    if t 13 < t 14 then .tail (address l.reject) t else .tail (address (l.start+152)) t
  increment : ∀ op w, runSegment code op 4 (l.start+152) w =
    .read 8 (op.plus (w 10) 1856) fun table =>
    let t := callSlot op w table
    .write 4 (op.plus (w 10) 1848) (op.low (t 14)) <|
    .tail (address (l.start+156)) t
  save : ∀ op w, runSegment code op 11 (l.start+156) w =
    .read 8 (op.plus (w 8) 0) fun data =>
    .read 8 (op.plus (w 9) 72) fun origin =>
    .read 8 (op.plus (w 8) 8) fun len =>
    .read 8 (op.plus (w 8) 16) fun pos =>
    let t := callSnapshot op w data origin len pos
    .write 4 (op.plus (t 12) 0) (op.low (t 10)) <|
    .write 4 (op.plus (t 12) 4) (op.low (t 13)) <|
    .write 4 (op.plus (t 12) 8) (op.low (t 15)) <|
    .write 1 (op.plus (t 12) 12) (op.byte (t 11)) <|
    .write 1 (op.plus (t 12) 13) (op.byte (t 23)) <|
    .tail (address (l.start+167)) t
  enter : ∀ op w, runSegment code op 6 (l.start+167) w =
    .read 8 (op.plus (w 26) 0) fun data =>
    .read 8 (op.plus (w 26) 8) fun len =>
    .write 8 (op.plus (w 8) 0) data <|
    .write 8 (op.plus (w 8) 8) len <|
    .write 8 (op.plus (w 8) 16) 0 <|
    .tail (address (l.reject+1)) (put (put w 10 data) 11 len)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
