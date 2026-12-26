import Link.Image

/-! The first look at a backward bitstream. Count from the low end of
    the buffer, then choose either a full window or a short byte loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def lookCount (op : Alu) (u : Registers) :=
  let v := put (put u 16 (op.addWord (u 15) 7)) 5 (op.plus 0 63)
  put v 17 (op.shift (v 16) 3)

def lookSetup (op : Alu) (u : Registers) (base : Nat) :=
  let v := put (put (put u 16 (op.plus 0 0)) 5 (op.ltU (u 17) 1)) 6 base
  let v := put v 17 (op.plus base (u 17))
  put (put v 17 (op.plus (v 17) (v 5))) 5 (op.plus base 0)

def lookByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 6 x) 16 (op.right (u 16) 8)
  let v := put (put v 6 (op.left x 56)) 5 (op.plus (u 5) 1)
  put v 16 (op.join (v 6) (v 16))

structure LookCode (code : List Insn) (start : Nat) : Prop where
  count : ∀ op u, runSegment code op 4 (start+825) u =
    let v := lookCount op u
    if v 5 ≥ v 16 then .tail (address (start+854)) v else .tail (address (start+829)) v
  short : ∀ op u, runSegment code op 2 (start+854) u =
    let v := put u 5 (op.plus 0 8)
    if u 16 ≥ v 5 then .tail (address (start+901)) v else .tail (address (start+856)) v
  zero : ∀ op u, runSegment code op 2 (start+856) u =
    .tail (address (start+913)) (put u 16 (op.plus 0 0))
  setup : ∀ op u, runSegment code op 6 (start+901) u =
    .read 8 (op.plus (u 2) 88) fun base => .tail (address (start+907)) (lookSetup op u base)
  next : ∀ op u, runSegment code op 6 (start+907) u =
    .read 1 (op.plus (u 5) 0) fun x =>
      let v := lookByte op u x
      if v 5 ≠ u 17 then .tail (address (start+907)) v else .tail (address (start+913)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
