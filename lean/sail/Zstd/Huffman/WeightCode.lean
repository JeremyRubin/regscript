import Link.Image

/-! An existing tree is required for type three. Type two selects
    packed nibbles or FSE-compressed weights by the sign of the
    first byte loaded from the literal payload. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def weightRegs (op : Alu) (w : Registers) (b work : Nat) :=
  let t := put (put w 21 (op.signed 8 b)) 20 work
  put (put t 22 (op.plus (w 12) 1)) 23 (op.plus (w 23) (2^64-1))

structure WeightCode (code : List Insn) (start : Nat) : Prop where
  empty : ∀ op w, runSegment code op 1 (start+79) w =
    if w 23 = 0 then .tail (address (start+502)) w else .tail (address (start+80)) w
  sign : ∀ op w, runSegment code op 5 (start+80) w =
    .read 1 (op.plus (w 12) 0) fun b =>
    .read 8 (op.plus (w 10) 0) fun work =>
      let t := weightRegs op w b work
      if op.signedKey (t 21) < op.signedKey 0 then .tail (address (start+281)) t
      else .tail (address (start+85)) t
  check : ∀ op w, runSegment code op 1 (start+85) w =
    if w 23 < w 21 then .tail (address (start+502)) w else .tail (address (start+86)) w
  tree : ∀ op w, runSegment code op 2 (start+211) w =
    .read 4 (op.plus (w 10) 8) fun log =>
      let t := put w 11 (op.signed 32 log)
      if t 11 = 0 then .tail (address (start+503)) t else .tail (address (start+213)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
