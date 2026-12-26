import Link.Image

/-! Install the destination before extracting the source owner. The
    planner's last-use write occurs only on a successful comparison. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def arrive (op : Alu) (w : Registers) (base : Nat) :=
  let twice := op.left (w 12) 1
  let t := put (put (put w 13 twice) 14 base) 13 (op.plus (w 18) twice)
  let offset := op.leftWord (w 12) 11
  put (put t 11 offset) 11 (op.plus base offset)

def source (op : Alu) (w : Registers) :=
  let t := put w 15 (op.left (w 14) 1)
  put t 15 (op.plus (w 18) (t 15))

def check (op : Alu) (w : Registers) (owner : Nat) :=
  let diff := op.xor (w 13) owner
  put (put (put w 15 owner) 16 diff) 19 (op.ltU diff 1)

def note (op : Alu) (w : Registers) :=
  let p := op.left (w 13) 1
  let t := put (put w 10 (op.right (w 10) 11)) 13 p
  put t 13 (op.plus (w 15) p)

structure RouteCode (code : List Insn) (start : Nat) : Prop where
  more : ∀ op w, runSegment code op 2 (start+38) w =
    let r := put w 26 (op.subWord (w 26) (w 8))
    if r 26 = 0 then .tail (address (start+207)) r else .tail (address (start+40)) r
  pos : ∀ op w, runSegment code op 3 (start+40) w =
    .read 4 (op.plus (w 18) 8) fun p =>
      let t := put (put w 10 p) 20 (op.mask p 2047)
      if t 20 = 0 then .tail (address (start+45)) t else .tail (address (start+43)) t
  current : ∀ op w, runSegment code op 2 (start+43) w =
    .read 8 (op.plus (w 18) 152) fun cur => .tail (address (start+71)) (put w 11 cur)
  install : ∀ op w, runSegment code op 7 (start+64) w =
    .read 8 (op.plus (w 18) 0) fun base =>
      let t := arrive op w base
      .write 2 (op.plus (t 13) 24) (op.half (w 11)) <|
      .write 8 (op.plus (w 18) 152) (t 11) <|
      .tail (address (start+71)) t
  src : ∀ op w, runSegment code op 1 (start+71) w =
    .tail (address (start+72)) (put w 12 (op.subWord (w 10) (w 9)))
  owner : ∀ op w, runSegment code op 6 (start+91) w =
    let u := source op w
    .read 2 (op.plus (u 15) 24) fun id =>
      let t := check op u id
      if w 13 ≠ id then .tail (address (start+207)) t else .tail (address (start+97)) t
  plan : ∀ op w, runSegment code op 2 (start+97) w =
    .read 8 (op.plus (w 18) 176) fun a =>
      if a = 0 then .tail (address (start+103)) (put w 15 a)
      else .tail (address (start+99)) (put w 15 a)
  save : ∀ op w, runSegment code op 4 (start+99) w =
    let t := note op w
    .write 2 (op.plus (t 13) 0) (op.half (t 10)) <|
    .tail (address (start+103)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
