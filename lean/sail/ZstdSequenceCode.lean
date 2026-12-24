import ZstdBlockCode

/-! The nonzero sequence-count path in compressed_block, including the
  compiler's reciprocal multiplication for the number of matches that
  fit, the mode-byte check and the call to the first sequence table. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def countStart (op : Alu) (w : Registers) :=
  put (put w 12 (op.left (w 26) 56)) 11 (op.plus (w 9) 1)

def countSize (op : Alu) (w : Registers) :=
  let x := op.plus (w 26) (2^64-255)
  let y := op.ltU x 1
  put (put (put w 12 x) 20 y) 20 (op.plus y 1)

def countNext (op : Alu) (w : Registers) :=
  put (put (put w 18 (op.minus (w 18) (w 20))) 12 (op.plus 0 255)) 20 (op.plus (w 11) (w 20))

def countPair (op : Alu) (w : Registers) (lo : Nat) :=
  let hi := op.left (w 26) 8
  let n := op.join hi lo
  let t := put (put (put (put w 11 lo) 26 hi) 26 n) 11 (2^64-32768)
  put t 26 (op.plus n (2^64-32768))

def countTriple (op : Alu) (w : Registers) (hi lo : Nat) :=
  let x := op.left hi 8
  let n := op.join x lo
  let off := op.plus 32768 (2^64-256)
  let t := put (put (put (put w 11 hi) 12 lo) 11 x) 11 n
  put (put (put t 12 32768) 26 off) 26 (op.plus n off)

def countRoom (op : Alu) (w : Registers) :=
  let space := op.subWord (w 14) (w 15)
  let upper := 0xffffffffaaaab000
  let x := op.left space 32
  let y := op.plus upper (2^64-0x555)
  let z := op.left y 32
  let high := op.mulHigh x z
  let t := put (put (put (put w 27 space) 11 upper) 12 x) 11 y
  put (put (put (put t 11 z) 11 high) 11 (op.right high 33)) 12 (op.plus (w 26) (2^64-1))

def modeRegs (op : Alu) (w : Registers) (mode work : Nat) :=
  let t := put (put (put w 14 mode) 9 work) 11 (op.plus (w 20) 1)
  put (put t 18 (op.plus (w 18) (2^64-1))) 12 (op.mask mode 3)

def tableArgs (op : Alu) (w : Registers) :=
  let t := put (put (put w 8 (op.plus (w 13) 0)) 14 (op.right (w 14) 6)) 11 (op.plus (w 2) 192)
  put (put (put t 18 (op.plus (w 10) 0)) 12 (op.plus (w 9) 0)) 13 (op.plus 0 0)

structure CountCode (code : List Insn) (start table : Nat) : Prop where
  branch : ∀ op w, runSegment code op 3 (start+135) w =
    let t := countStart op w
    if op.signedKey (t 12) < op.signedKey 0 then .tail (address (start+252)) t
    else .tail (address (start+138)) t
  short : ∀ op w, runSegment code op 1 (start+138) w =
    .tail (address (start+139)) (put w 20 (op.plus (w 11) 0))
  size : ∀ op w, runSegment code op 4 (start+252) w =
    let t := countSize op w
    if w 18 < t 20 then .tail (address (start+502)) t else .tail (address (start+256)) t
  next : ∀ op w, runSegment code op 4 (start+256) w =
    let t := countNext op w
    if w 26 ≠ op.plus 0 255 then .tail (address (start+385)) t else .tail (address (start+260)) t
  pair : ∀ op w, runSegment code op 6 (start+385) w =
    .read 1 (op.plus (w 11) 0) fun lo => .tail (address (start+139)) (countPair op w lo)
  triple : ∀ op w, runSegment code op 8 (start+260) w =
    .read 1 (op.plus (w 9) 2) fun hi =>
      .read 1 (op.plus (w 9) 1) fun lo => .tail (address (start+139)) (countTriple op w hi lo)
  room : ∀ op w, runSegment code op 9 (start+139) w =
    let t := countRoom op w
    if t 12 ≥ t 11 then .tail (address (start+502)) t else .tail (address (start+148)) t
  empty : ∀ op w, runSegment code op 1 (start+148) w =
    (if w 18 = 0 then .tail (address (start+502)) w else .tail (address (start+149)) w)
  modes : ∀ op w, runSegment code op 8 (start+149) w =
    .read 1 (op.plus (w 20) 0) fun mode =>
      .read 8 (op.plus (w 10) 0) fun work =>
        let t := modeRegs op w mode work
        .write 8 (op.plus (w 2) 192) (t 11) <|
        .write 8 (op.plus (w 2) 200) (t 18) <|
        if t 12 ≠ 0 then .tail (address (start+502)) t else .tail (address (start+157)) t
  args : ∀ op w, runSegment code op 6 (start+157) w =
    .tail (address (start+163)) (tableArgs op w)
  call : Replay.callTarget code (start+163) = some (address table)
  failed : ∀ op w, runSegment code op 1 (start+165) w =
    (if w 10 = 0 then .tail (address (start+502)) w else .tail (address (start+166)) w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
