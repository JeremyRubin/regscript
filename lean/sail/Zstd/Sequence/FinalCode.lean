import Link.Image

/-! The sequence loop must exhaust its bitstream exactly. On success
    even an empty literal suffix goes through the common emitter call. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

structure FinalCode (code : List Insn) (start : Nat) : Prop where
  check : ∀ op w, runSegment code op 1 (start+1480) w =
    if w 31 ≠ 0 then .tail (address (start+502)) w else .tail (address (start+1481)) w
  prepare : ∀ op w, runSegment code op 5 (start+1481) w =
    .read 4 (op.plus (w 2) 108) fun count =>
      let r := put (put w 13 (op.signed 32 count)) 12 (op.plus (w 2) 96)
      .tail (address (start+248)) (put (put r 10 (op.plus (w 18) 0)) 11 (op.plus (w 8) 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
