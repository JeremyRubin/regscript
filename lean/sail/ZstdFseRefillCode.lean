import ZstdFseWidthCode

/-! The compiled header refill first checks that the whole field fits.
    It then loads one byte at a time, at most twice for a nine-bit field. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

def lastIndex (op : Alu) (w : Registers) :=
  let inv := op.xor (w 30) (2^64-1)
  op.shift (op.plus (w 23) inv) 3

def indexRegs (op : Alu) (w : Registers) :=
  let inv := op.xor (w 30) (2^64-1)
  let t := put (put w 24 inv) 23 (op.plus (w 23) inv)
  put (put t 24 (lastIndex op w)) 23 (op.plus (w 11) 0)

def refillByte (op : Alu) (w : Registers) (x : Nat) :=
  let bits := op.leftWord x (w 30)
  let next := op.plus (w 21) 1
  let t := put (put (put w 11 x) 9 (op.plus (w 9) (2^64-1))) 24 next
  let u := put (put t 11 bits) 30 (op.addWord (w 30) 8)
  put (put u 18 (op.join bits (w 18))) 21 (op.plus next 0)

structure RefillCode (code : List Insn) (start : Nat) : Prop where
  limit : ∀ op w, runSegment code op 2 (start+100) w =
    let cap := op.minus 0 (w 21)
    let t := put w 11 cap
    if cap < w 9 then .tail (address (start+103)) t else .tail (address (start+102)) t
  length : ∀ op w, runSegment code op 1 (start+102) w =
    .tail (address (start+103)) (put w 11 (op.plus (w 9) 0))
  width : ∀ op w, runSegment code op 3 (start+103) w =
    let available := op.addWord (w 30) 8
    let t := put (put w 24 available) 23 (op.plus (w 22) 0)
    if available < w 22 then .tail (address (start+107)) t else .tail (address (start+106)) t
  cached : ∀ op w, runSegment code op 1 (start+106) w =
    .tail (address (start+107)) (put w 23 (op.plus (w 24) 0))
  index : ∀ op w, runSegment code op 5 (start+107) w =
    let t := indexRegs op w
    if w 11 < lastIndex op w then .tail (address (start+113)) t else .tail (address (start+112)) t
  select : ∀ op w, runSegment code op 1 (start+112) w =
    .tail (address (start+113)) (put w 23 (op.plus (w 24) 0))
  guard : ∀ op w, runSegment code op 1 (start+113) w =
    if w 11 = w 23 then .tail (address (start+20)) w else .tail (address (start+114)) w
  load : ∀ op w, runSegment code op 8 (start+114) w =
    .read 1 (op.plus (w 21) 0) fun x =>
      let t := refillByte op w x
      if t 30 < t 22 then .tail (address (start+114)) t else .tail (address (start+122)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
