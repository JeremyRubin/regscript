import Link.Image
import Link.Effects

/-! Dispatch reserves a count from the active stream before copying.
    Advancement checks that a finished stream has no bits left
    before selecting the next one. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

def streamEntry (op : Alu) (u : Registers) (available : Nat) :=
  let v := put (put u 17 (op.signed 32 available)) 11 (op.plus 0 63)
  put (put (put v 12 (op.plus 0 64)) 13 4096) 14 (op.plus 0 8)

def reserve (op : Alu) (u : Registers) (index total : Nat) :=
  let v := put (put (put u 16 index) 6 (op.signed 32 total)) 5 (op.subWord (u 17) (u 15))
  let v := put (put v 16 (op.left index 4)) 6 (op.subWord (v 6) (u 15))
  put v 16 (op.plus (u 9) (v 16))

structure DispatchCode (code : List Insn) (start : Nat) : Prop where
  entry : ∀ op u, runSegment code op 6 (start+238) u =
    .read 4 (op.plus (u 9) 88) fun available =>
      .tail (address (start+249)) (streamEntry op u available)
  choose : ∀ op u, runSegment code op 2 (start+249) u =
    let v := put u 15 (op.plus (u 8) 0)
    if u 8 < u 17 then .tail (address (start+252)) v else .tail (address (start+251)) v
  all : ∀ op u, runSegment code op 1 (start+251) u =
    .tail (address (start+252)) (put u 15 (op.plus (u 17) 0))
  take : ∀ op u, runSegment code op 9 (start+252) u =
    .read 4 (op.plus (u 9) 80) fun index =>
    .read 4 (op.plus (u 9) 12) fun total =>
      let v := reserve op u index total
      .write 4 (op.plus (u 9) 88) (op.low (v 5)) <|
      .write 4 (op.plus (u 9) 12) (op.low (v 6)) <|
        if u 17 = 0 then .tail (address (start+336)) v else .tail (address (start+261)) v
  bits : ∀ op u, runSegment code op 2 (start+261) u =
    .read 4 (op.plus (u 16) 24) fun left =>
      .tail (address (start+263)) (put (put u 5 (op.signed 32 left)) 17 (op.plus (u 15) 0))

def nextStream (op : Alu) (u : Registers) (index segment total : Nat) :=
  let v := put (put (put u 17 (op.signed 32 index)) 5 (op.signed 32 segment)) 16 (op.signed 32 total)
  put v 17 (op.plus (v 17) 1)

def continueStream (op : Alu) (u : Registers) :=
  let v := put u 8 (op.subWord (u 8) (u 15))
  put (put v 20 (op.plus 0 1)) 17 (op.plus (u 5) 0)

structure AdvanceCode (code : List Insn) (start : Nat) : Prop where
  available : ∀ op u, runSegment code op 1 (start+335) u =
    .read 4 (op.plus (u 9) 88) fun n =>
      .tail (address (start+336)) (put u 5 (op.signed 32 n))
  someLeft : ∀ op u, runSegment code op 1 (start+336) u =
    if u 5 ≠ 0 then .tail (address (start+245)) u else .tail (address (start+337)) u
  exactEnd : ∀ op u, runSegment code op 2 (start+337) u =
    .read 4 (op.plus (u 16) 24) fun left =>
      let v := put u 16 (op.signed 32 left)
      if op.signed 32 left ≠ 0 then .tail (address (start+347)) v else .tail (address (start+339)) v
  select : ∀ op u, runSegment code op 6 (start+339) u =
    .read 4 (op.plus (u 9) 80) fun index =>
    .read 4 (op.plus (u 9) 84) fun segment =>
    .read 4 (op.plus (u 9) 12) fun total =>
      let v := nextStream op u index segment total
      .write 4 (op.plus (u 9) 80) (op.low (v 17)) <|
        if v 5 < v 16 then .tail (address (start+244)) v else .tail (address (start+345)) v
  last : ∀ op u, runSegment code op 2 (start+345) u =
    .tail (address (start+244)) (put u 5 (op.plus (u 16) 0))
  save : ∀ op u, runSegment code op 1 (start+244) u =
    .write 4 (op.plus (u 9) 88) (op.low (u 5)) (.tail (address (start+245)) u)
  more : ∀ op u, runSegment code op 4 (start+245) u =
    let v := continueStream op u
    if v 8 = 0 then .tail (address (start+360)) v else .tail (address (start+249)) v
  failed : ∀ op u, runSegment code op 2 (start+347) u =
    .tail (address (start+360)) (put u 20 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
