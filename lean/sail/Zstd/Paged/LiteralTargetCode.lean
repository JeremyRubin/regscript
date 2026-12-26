import Zstd.Paged.MatchLookupCode

/-! The literal emitter uses the same six-bit tape lookup as the
    match destination. Its record and threshold are in s3 and s6. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Match (Lookup)

noncomputable section

def room (op : Alu) (w : Registers) (pos : Nat) :=
  let offset := op.mask pos 2047
  let t := put (put w 12 pos) 10 offset
  put (put t 11 (op.minus (w 26) offset)) 20 (op.plus (w 8) 0)

def pageIndex (op : Alu) (w : Registers) :=
  let i := op.right (w 12) 11
  put (put (put w 11 i) 13 (op.right (w 12) 17)) 12 (op.plus i 0)

def arrive (op : Alu) (w : Registers) (base : Nat) :=
  let twice := op.left (w 12) 1
  let t := put (put (put w 13 twice) 14 base) 13 (op.plus (w 19) twice)
  let offset := op.leftWord (w 12) 11
  put (put t 11 offset) 11 (op.plus base offset)

structure TargetCode (code : List Insn) (start : Nat) : Prop where
  size : ∀ op w, runSegment code op 5 (start+41) w =
    .read 4 (op.plus (w 19) 8) fun pos =>
      let t := room op w pos
      if w 8 < t 11 then .tail (address (start+47)) t else .tail (address (start+46)) t
  clip : ∀ op w, runSegment code op 1 (start+46) w =
    .tail (address (start+47)) (put w 20 (op.plus (w 11) 0))
  test : ∀ op w, runSegment code op 1 (start+47) w =
    if w 10 = 0 then .tail (address (start+50)) w else .tail (address (start+48)) w
  current : ∀ op w, runSegment code op 2 (start+48) w =
    .read 8 (op.plus (w 19) 152) fun cur => .tail (address (start+76)) (put w 11 cur)
  first : ∀ op w, runSegment code op 4 (start+50) w =
    let r := pageIndex op w
    if r 13 = 0 then .tail (address (start+69)) r else .tail (address (start+54)) r
  tape : ∀ op w, runSegment code op 7 (start+54) w =
    .read 8 (op.plus (w 19) 16) fun ptr =>
      .tail (address (start+61)) (Lookup.dest.access op w ptr)
  byte : ∀ op w, runSegment code op 3 (start+61) w =
    .read 1 (op.plus (w 14) 0) fun lo =>
      let r := Lookup.dest.low op w lo
      if r 13 < w 22 then .tail (address (start+67)) r else .tail (address (start+64)) r
  pair : ∀ op w, runSegment code op 3 (start+64) w =
    .read 1 (op.plus (w 14) 1) fun hi =>
      .tail (address (start+67)) (Lookup.dest.high op w hi)
  result : ∀ op w, runSegment code op 2 (start+67) w =
    .tail (address (start+69)) (Lookup.dest.extract op w)
  install : ∀ op w, runSegment code op 7 (start+69) w =
    .read 8 (op.plus (w 19) 0) fun base =>
      let t := arrive op w base
      .write 2 (op.plus (t 13) 24) (op.half (w 11)) <|
      .write 8 (op.plus (w 19) 152) (t 11) <|
      .tail (address (start+76)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
