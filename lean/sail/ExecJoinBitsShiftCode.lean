import ExecBaseByteCode

/-! JOIN_BITS handles a full-width shift separately. The ordinary
  path checks both inputs before combining them and calling write_uint. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

def joinWidth (l r shift : UInt8) := 1 + l/128 + 2*(r/128) + 4*(shift/128)

def widthRegs (op : Alu) (w : Registers) :=
  let lo := op.right (w 20) 6
  let hi := op.right (w 19) 7
  let shift := op.right (w 18) 5
  let t := put (put (put w 10 lo) 11 hi) 13 shift
  let mid := op.join hi (op.mask lo 2)
  let high := op.mask shift 4
  let u := put (put (put t 10 (op.mask lo 2)) 10 mid) 13 high
  put (put u 10 (op.join mid high)) 13 (op.plus (op.join mid high) 1)

structure JoinBitsShift (code : List Insn) (start word : Nat) : Prop where
  amount : ∀ op w, runSegment code op 3 (start+192) w =
    .read 1 (op.plus (w 2) 1559) fun shift =>
      let t := put (put w 13 shift) 10 (op.plus 0 64)
      if shift ≠ t 10 then .tail (address (start+525)) t else .tail (address (start+195)) t
  full : ∀ w, runSegment code rv 1 (start+195) w =
    if w 11 ≠ 0 then .tail (address (start+738)) w else .tail (address (start+196)) w
  skip : ∀ w, runSegment code rv 1 (start+196) w = .tail (address (start+533)) w
  low : ∀ op w, runSegment code op 3 (start+525) w =
    let top := op.right (w 12) (w 13%64)
    let t := put (put w 14 top) 10 (op.plus 0 0)
    if top ≠ 0 then .tail (address (start+739)) t else .tail (address (start+528)) t
  high : ∀ op w, runSegment code op 3 (start+528) w =
    let mask := op.plus 0 (2^64-1)
    let bound := op.right mask (w 13%64)
    let t := put (put w 14 mask) 14 bound
    if bound < w 11 then .tail (address (start+739)) t else .tail (address (start+531)) t
  join : ∀ op w, runSegment code op 2 (start+531) w =
    let x := op.left (w 11) (w 13%64)
    .tail (address (start+533)) (put (put w 10 x) 12 (op.join x (w 12)))
  width : ∀ op w, runSegment code op 8 (start+533) w =
    .tail (address (start+541)) (widthRegs op w)
  args : ∀ op w, runSegment code op 3 (start+541) w =
    .tail (address (start+544))
      (put (put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0)) 14 (op.plus 0 0))
  call : Replay.callTarget code (start+544) = some (address word)
  resume : ∀ w, runSegment code rv 1 (start+546) w = .tail (address (start+739)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
