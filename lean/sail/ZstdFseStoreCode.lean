import ZstdFseCode
import RegScript.RV.Transfer

/-! The frequency store in read_fse, the shared loop latch and the
    final two-symbol guard before the call to build_fse. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

structure StoreCode (code : List Insn) (start build : Nat) : Prop where
  write : ∀ op w, runSegment code op 7 (start+152) w =
    let n := op.addWord (w 13) 1
    let hi := op.left (w 13) 32
    let stride := op.right hi 31
    let p := op.plus (w 20) stride
    let x := op.addWord (w 23) (2^64-1)
    let t := put (put (put w 22 n) 13 hi) 13 stride
    let t := put (put t 13 p) 11 x
    .write 2 (op.plus p 0) (op.half x) <|
      if x = 0 then .tail (address (start+166)) t else .tail (address (start+159)) t
  choose : ∀ op w, runSegment code op 1 (start+159) w =
    (if w 23 ≠ 0 then .tail (address (start+161)) w else .tail (address (start+160)) w)
  one : ∀ op w, runSegment code op 1 (start+160) w =
    .tail (address (start+161)) (put w 11 (op.plus 0 1))
  debit : ∀ op w, runSegment code op 2 (start+161) w =
    .tail (address (start+163))
      (put (put w 19 (op.subWord (w 19) (w 11))) 14 (op.addWord (w 14) 1))
  latch : ∀ op w, runSegment code op 2 (start+163) w =
    let t := put w 13 (op.plus (w 22) 0)
    if w 19 ≠ 0 then .tail (address (start+68)) t else .tail (address (start+165)) t
  exit : ∀ op w, runSegment code op 1 (start+165) w =
    .tail (address (start+183)) w
  check : ∀ op w, runSegment code op 2 (start+183) w =
    let t := put w 11 (op.plus 0 2)
    if w 14 < op.plus 0 2 then .tail (address (start+20)) t
    else .tail (address (start+185)) t
  prepare : ∀ op w, runSegment code op 4 (start+185) w =
    (.write 8 (op.plus (w 12) 0) (w 21) <|
    .write 8 (op.plus (w 12) 8) (w 9) <|
    .tail (address (start+189)) (put (put w 12 (op.plus (w 2) 14)) 11 (op.plus (w 8) 0)))
  call : Replay.callTarget code (start+189) = some (address build)
  success : ∀ op w, runSegment code op 2 (start+191) w =
    .tail (address (start+21)) (put w 11 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
