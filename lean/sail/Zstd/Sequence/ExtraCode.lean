import Link.Image

/-! Consume the extra bits of a sequence. The literal length check
    fails at +502. The match length check already cleared a1 and
    jumps directly to +503. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def extraLLAddress (op : Alu) (w : Registers) :=
  op.plus (op.plus 0x1c000 (2^64-0x314)) (op.left (w 13) 2)

def extraAlign (op : Alu) (w : Registers) (room ll : Nat) :=
  let pad := op.subWord 0 (w 31)
  let v := put (put (put w 5 pad) 13 (op.left (w 13) 2)) 24 (op.signed 32 room)
  let v := put (put v 5 (op.mask pad 7)) 28 0x1c000
  let v := put (put v 28 (op.plus 0x1c000 (2^64-0x314))) 28 (extraLLAddress op w)
  put (put v 13 (op.left (w 11) (v 5 % 64))) 5 (op.signed 32 ll)

def extraLiteral (op : Alu) (w : Registers) :=
  let matchWord := op.left (w 13) (w 10 % 64)
  let litWord := op.left matchWord (w 17 % 64)
  let v := put (put w 11 matchWord) 28 litWord
  let v := put (put v 29 (op.right litWord 1)) 30 (op.xor (w 6) (2^64-1))
  let v := put v 29 (op.right (v 29) (v 30 % 64))
  put v 22 (op.addWord (w 5) (v 29))

def extraMLAddress (op : Alu) (w : Registers) :=
  op.plus (op.plus 0x1c000 (2^64-0x420)) (op.left (w 16) 2)

def extraLoadML (op : Alu) (w : Registers) (ml : Nat) :=
  let v := put (put w 16 (op.left (w 16) 2)) 5 0x1c000
  let v := put (put v 5 (op.plus 0x1c000 (2^64-0x420))) 16 (extraMLAddress op w)
  put v 16 (op.signed 32 ml)

def extraMatch (op : Alu) (w : Registers) :=
  let v := put (put w 11 (op.right (w 11) 1)) 17 (op.xor (w 17) (2^64-1))
  let v := put v 11 (op.right (v 11) (v 17 % 64))
  put (put v 21 (op.addWord (w 16) (v 11))) 11 (op.plus 0 0)

def extraUpdate (op : Alu) (w : Registers) :=
  put (put w 26 (op.addWord (w 26) (2^64-1))) 31 (op.subWord (w 31) (w 7))

structure ExtraCode (code : List Insn) (start : Nat) : Prop where
  align : ∀ op w, runSegment code op 9 (start+1032) w =
    .read 4 (op.plus (w 2) 108) fun room =>
    .read 4 (op.plus (extraLLAddress op w) 0) fun ll =>
      .tail (address (start+1041)) (extraAlign op w room ll)
  literal : ∀ op w, runSegment code op 7 (start+1041) w =
    let v := extraLiteral op w
    if w 24 < v 22 then .tail (address (start+502)) v else .tail (address (start+1048)) v
  loadML : ∀ op w, runSegment code op 5 (start+1048) w =
    .read 4 (op.plus (extraMLAddress op w) 0) fun ml =>
      .tail (address (start+1053)) (extraLoadML op w ml)
  matchLength : ∀ op w, runSegment code op 6 (start+1053) w =
    let v := extraMatch op w
    if w 27 < v 21 then .tail (address (start+503)) v else .tail (address (start+1059)) v
  update : ∀ op w, runSegment code op 3 (start+1059) w =
    let v := extraUpdate op w
    if v 26 = 0 then .tail (address (start+1144)) v else .tail (address (start+1062)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
