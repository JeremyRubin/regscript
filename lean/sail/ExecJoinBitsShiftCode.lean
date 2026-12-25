import ExecBaseByteCode

/-! JOIN_BITS handles a full-width shift separately. The ordinary
  path checks both inputs before combining them and calling write_uint. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

structure JoinBitsShift (code : List Insn) (start word : Nat) : Prop where
  amount : ∀ w, runSegment code rv 2 (start+600) w =
    if w 11 ≠ 64 then .tail (address (start+604)) (put w 10 64)
    else .tail (address (start+602)) (put w 10 64)
  full : ∀ w, runSegment code rv 1 (start+602) w =
    if w 13 ≠ 0 then .tail (address (start+825)) w else .tail (address (start+603)) w
  skip : ∀ w, runSegment code rv 1 (start+603) w = .tail (address (start+612)) w
  low : ∀ op w, runSegment code op 3 (start+604) w =
    let top := op.right (w 12) (w 11%64)
    let t := put (put w 14 top) 10 (op.plus 0 0)
    if top ≠ 0 then .tail (address (start+826)) t else .tail (address (start+607)) t
  high : ∀ op w, runSegment code op 3 (start+607) w =
    let mask := op.plus 0 (2^64-1)
    let bound := op.right mask (w 11%64)
    let t := put (put w 14 mask) 14 bound
    if bound < w 13 then .tail (address (start+826)) t else .tail (address (start+610)) t
  join : ∀ op w, runSegment code op 2 (start+610) w =
    let x := op.left (w 13) (w 11%64)
    .tail (address (start+612)) (put (put w 10 x) 12 (op.join (w 12) x))
  args : ∀ op w, runSegment code op 3 (start+612) w =
    .read 1 (op.plus (w 2) 1583) fun width =>
      .tail (address (start+615))
        (put (put (put w 13 width) 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0))
  call : Replay.callTarget code (start+615) = some (address word)
  resume : ∀ w, runSegment code rv 1 (start+617) w = .tail (address (start+826)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
