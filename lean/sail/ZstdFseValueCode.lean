import ZstdFseCode

/-! The frequency field and optional extra bit in read_fse. The three
    branches meet just before the value-minus-one store. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

def extractRegs (op : Alu) (w : Registers) :=
  let limit := op.leftWord (w 16) (w 22)
  let upper := op.leftWord (w 17) (w 22)
  let diff := op.subWord limit (w 19)
  let mask := op.xor upper (2^64-1)
  let a := put (put (put (put w 11 limit) 21 upper) 25 diff) 11 mask
  let b := put (put a 21 (op.addWord diff (2^64-2))) 23 (op.mask (w 18) mask)
  put (put b 18 (op.shift (w 18) (w 22))) 30 (op.subWord (w 30) (w 22))

def fetchRegs (op : Alu) (w : Registers) (byte : Nat) :=
  let a := put (put w 11 byte) 9 (op.plus (w 9) (2^64-1))
  let b := put a 21 (op.plus (w 24) 1)
  put (put b 18 (op.join (w 18) byte)) 30 (op.plus 0 8)

def bitRegs (op : Alu) (w : Registers) :=
  let a := put w 11 (op.mask (w 18) 1)
  put (put a 18 (op.shift (w 18) 1)) 30 (op.addWord (w 30) (2^64-1))

def adjustRegs (op : Alu) (w : Registers) :=
  let radix := op.leftWord (w 5) (w 22)
  let delta := op.subWord radix (w 25)
  let sum := op.plus delta (w 23)
  put (put (put (put w 11 radix) 11 delta) 11 sum) 23 (op.addWord sum 2)

structure ValueCode (code : List Insn) (start : Nat) : Prop where
  extract : ∀ op w, runSegment code op 8 (start+122) w =
    .tail (address (start+130)) (extractRegs op w)
  threshold : ∀ op w, runSegment code op 1 (start+130) w =
    (if w 23 ≥ w 21 then .tail (address (start+133)) w else .tail (address (start+131)) w)
  short : ∀ op w, runSegment code op 2 (start+131) w =
    .tail (address (start+152)) (put w 21 (op.plus (w 24) 0))
  empty : ∀ op w, runSegment code op 1 (start+133) w =
    (if w 30 = 0 then .tail (address (start+136)) w else .tail (address (start+134)) w)
  cached : ∀ op w, runSegment code op 2 (start+134) w =
    .tail (address (start+144)) (put w 21 (op.plus (w 24) 0))
  length : ∀ op w, runSegment code op 2 (start+136) w =
    let a := put w 11 (op.plus 0 0)
    if w 9 = 0 then .tail (address (start+21)) a else .tail (address (start+138)) a
  pointer : ∀ op w, runSegment code op 1 (start+138) w =
    (if w 24 = 0 then .tail (address (start+21)) w else .tail (address (start+139)) w)
  fetch : ∀ op w, runSegment code op 5 (start+139) w =
    .read 1 (op.plus (w 24) 0) fun b => .tail (address (start+144)) (fetchRegs op w b)
  extra : ∀ op w, runSegment code op 4 (start+144) w =
    let t := bitRegs op w
    if t 11 = 0 then .tail (address (start+152)) t else .tail (address (start+148)) t
  adjust : ∀ op w, runSegment code op 4 (start+148) w =
    .tail (address (start+152)) (adjustRegs op w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
