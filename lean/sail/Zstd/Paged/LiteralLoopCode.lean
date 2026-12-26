import ZstdEmitCode

/-! The literals loop initializes constants once. A failed decoding
    sets the result to zero. A drained request sets it to one. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

def constants (op : Alu) (w : Registers) :=
  let t := put (put (put w 21 (op.plus 0 1)) 22 (op.plus 0 3)) 23 (op.plus 0 63)
  let u := put (put t 24 (op.plus 0 64)) 25 4096
  put (put u 26 (op.left (op.plus 0 1) 11)) 27 (op.plus 0 8)

structure LoopCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 8 (start+22) w =
    .tail (address (start+41)) (constants op w)
  count : ∀ op w, runSegment code op 2 (start+39) w =
    let n := op.subWord (w 8) (w 20)
    let t := put w 8 n
    if n = 0 then .tail (address (start+376)) t else .tail (address (start+41)) t
  fail : ∀ op w, runSegment code op 2 (start+347) w =
    .tail (address (start+360)) (put w 20 (op.plus 0 0))
  done : ∀ op w, runSegment code op 2 (start+376) w =
    .tail (address (start+360)) (put w 20 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
