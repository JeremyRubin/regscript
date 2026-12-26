import Link.Image

/-! The first loop in build_fse reads each signed frequency as an
    unsigned halfword. Only the -1 case writes a table symbol. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

noncomputable section

def enter (op : Alu) (w : Registers) :=
  let t := put (put w 2 (op.plus (w 2) (2^64-112))) 14 (op.plus 0 1)
  put t 14 (op.leftWord (t 14) (w 11))

def startInit (op : Alu) (w : Registers) :=
  let t := put (put (put w 16 (op.plus 0 0)) 13 (op.left (w 13) 32)) 17 (op.plus (w 2) 6)
  let t := put (put (put t 5 65536) 13 (op.right (t 13) 32)) 5 (op.plus 65536 (2^64-1))
  put (put t 6 (op.plus (w 12) 0)) 15 (op.plus (w 14) 0)

def rareInit (op : Alu) (w : Registers) :=
  let t := put w 15 (op.addWord (w 15) (2^64-1))
  let t := put t 28 (op.left (t 15) 32)
  let t := put t 28 (op.right (t 28) 30)
  put t 28 (op.plus (w 10) (t 28))

def nextInit (op : Alu) (w : Registers) :=
  put (put (put w 16 (op.plus (w 16) 1)) 6 (op.plus (w 6) 2)) 17 (op.plus (w 17) 2)

structure InitCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 4 start w =
    let t := Build.enter op w
    if w 13 = 0 then .tail (address (start+53)) t else .tail (address (start+4)) t
  startLoop : ∀ op w, runSegment code op 9 (start+4) w =
    .tail (address (start+18)) (startInit op w)
  load : ∀ op w, runSegment code op 2 (start+18) w =
    .read 2 (op.plus (w 6) 0) fun x =>
      if x ≠ w 5 then .tail (address (start+25)) (put w 7 x)
      else .tail (address (start+20)) (put w 7 x)
  rare : ∀ op w, runSegment code op 5 (start+20) w =
    let t := rareInit op w
    .write 1 (op.plus (t 28) 2) (op.byte (w 16)) (.tail (address (start+25)) t)
  sign : ∀ op w, runSegment code op 2 (start+25) w =
    let t := put w 28 (op.left (w 7) 48)
    if op.signedKey (t 28) ≥ op.signedKey 0 then .tail (address (start+13)) t
    else .tail (address (start+27)) t
  one : ∀ op w, runSegment code op 2 (start+27) w =
    .tail (address (start+13)) (put w 7 (op.plus 0 1))
  counter : ∀ op w, runSegment code op 5 (start+13) w =
    let t := nextInit op w
    .write 2 (op.plus (w 17) 0) (op.half (w 7)) <|
      if w 13 = t 16 then .tail (address (start+29)) t else .tail (address (start+18)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
