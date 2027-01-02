import ExecBaseByte
import ExecPolicyVerifyExit

/-! JOIN_BITS reads the three packed bytes before calling rs_source
  twice. Registers s2 through s4 retain the high width bits. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

structure JoinFields (w : Registers) (l r shift : UInt8) : Prop where
  raw : w 18 = shift.toNat
  high : w 19 = l.toNat
  low : w 20 = r.toNat

structure JoinRead (code : List Insn) (start byte source : Nat) : Prop where
  present : ∀ w, runSegment code rv 1 (start+136) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+137)) w
  right : ByteCall code (start+137) 1583 byte
  checked : ∀ w, runSegment code rv 1 (start+141) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+142)) w
  amount : ByteCall code (start+142) 1559 byte
  valid : ∀ w, runSegment code rv 1 (start+146) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+147)) w
  limit : ∀ op w, runSegment code op 7 (start+147) w =
    .read 1 (op.plus (w 2) 1559) fun shift =>
    .read 1 (op.plus (w 2) 1560) fun hi =>
    .read 1 (op.plus (w 2) 1583) fun lo =>
      let x := op.mask shift 127
      let t := put (put (put (put (put w 18 shift) 19 hi) 20 lo) 10 x) 11 (op.plus 0 64)
      .write 1 (op.plus (w 2) 1559) (op.byte x) <|
        if t 11 < x then .tail (address (start+738)) t else .tail (address (start+154)) t
  first : ∀ op w, runSegment code op 3 (start+154) w =
    let t := put (put w 11 (op.mask (w 19) 127)) 12 (op.plus (w 2) 528)
    .tail (address (start+157)) (put t 10 (op.plus (w 8) 0))
  firstCall : Replay.callTarget code (start+157) = some (address source)
  firstPC : address (start+159) < 2^64
  leftOK : ∀ w, runSegment code rv 1 (start+159) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+160)) w
  second : ∀ op w, runSegment code op 4 (start+160) w =
    .read 1 (op.plus (w 2) 1583) fun lo =>
      let t := put (put (put w 10 lo) 11 (op.mask lo 127)) 12 (op.plus (w 2) 8)
      .tail (address (start+164)) (put t 10 (op.plus (w 8) 0))
  secondCall : Replay.callTarget code (start+164) = some (address source)
  secondPC : address (start+166) < 2^64
  rightOK : ∀ op w, runSegment code op 3 (start+166) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+739)) t else .tail (address (start+169)) t
  high : ∀ op w, runSegment code op 3 (start+169) w =
    .read 8 (op.plus (w 2) 536) fun len =>
      let t := put (put w 12 len) 11 (op.plus 0 8)
      if t 11 < len then .tail (address (start+739)) t else .tail (address (start+172)) t
  low : ∀ op w, runSegment code op 2 (start+172) w =
    .read 8 (op.plus (w 2) 16) fun len =>
      let t := put w 13 len
      if w 11 < len then .tail (address (start+739)) t else .tail (address (start+174)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
