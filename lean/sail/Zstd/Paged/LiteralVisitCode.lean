import Link.Image
import Link.Effects

/-! The paged loop writes a fragment before returning to the page
    transition. Its remaining request is held in a1. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

def reserve (op : Alu) (u : Registers) (index total : Nat) :=
  let v := put (put (put u 13 index) 15 (op.signed 32 total)) 14 (op.subWord (u 14) (u 12))
  let v := put (put v 13 (op.left index 4)) 15 (op.subWord (v 15) (u 12))
  put v 13 (op.plus (u 9) (v 13))

structure DispatchCode (code : List Insn) (start : Nat) : Prop where
  gate : ∀ op u, runSegment code op 3 (start+76) u =
    .read 4 (op.plus (u 9) 8) fun tag =>
      let v := put (put u 12 (op.signed 32 tag)) 10 (op.plus (u 11) (u 10))
      if op.signed 32 tag = 0 then .tail (address (start+86)) v else .tail (address (start+79)) v
  kind : ∀ op u, runSegment code op 1 (start+79) u =
    if u 12 ≠ u 21 then .tail (address (start+92)) u else .tail (address (start+80)) u
  coded : ∀ op u, runSegment code op 3 (start+92) u =
    .read 4 (op.plus (u 9) 88) fun avail =>
      .tail (address (start+98)) (put (put u 14 (op.signed 32 avail)) 11 (op.plus (u 20) 0))
  choose : ∀ op u, runSegment code op 2 (start+98) u =
    let v := put u 12 (op.addWord (u 11) 0)
    if v 12 < u 14 then .tail (address (start+101)) v else .tail (address (start+100)) v
  all : ∀ op u, runSegment code op 1 (start+100) u =
    .tail (address (start+101)) (put u 12 (op.plus (u 14) 0))
  take : ∀ op u, runSegment code op 9 (start+101) u =
    .read 4 (op.plus (u 9) 80) fun index =>
    .read 4 (op.plus (u 9) 12) fun total =>
      let v := reserve op u index total
      .write 4 (op.plus (u 9) 88) (op.low (v 14)) <|
      .write 4 (op.plus (u 9) 12) (op.low (v 15)) <|
        if u 12 = 0 then .tail (address (start+185)) v else .tail (address (start+110)) v
  bits : ∀ op u, runSegment code op 2 (start+110) u =
    .read 4 (op.plus (u 13) 24) fun left =>
      .tail (address (start+112)) (put (put u 15 (op.signed 32 left)) 14 (op.plus (u 12) 0))

def nextStream (op : Alu) (u : Registers) (index segment total : Nat) :=
  let v := put (put (put u 15 (op.signed 32 index)) 14 (op.signed 32 segment)) 13 (op.signed 32 total)
  put v 15 (op.plus (v 15) 1)

structure AdvanceCode (code : List Insn) (start : Nat) : Prop where
  available : ∀ op u, runSegment code op 1 (start+184) u =
    .read 4 (op.plus (u 9) 88) fun n =>
      .tail (address (start+185)) (put u 14 (op.signed 32 n))
  someLeft : ∀ op u, runSegment code op 1 (start+185) u =
    if u 14 ≠ 0 then .tail (address (start+96)) u else .tail (address (start+186)) u
  exactEnd : ∀ op u, runSegment code op 2 (start+186) u =
    .read 4 (op.plus (u 13) 24) fun left =>
      let v := put u 13 (op.signed 32 left)
      if op.signed 32 left ≠ 0 then .tail (address (start+347)) v else .tail (address (start+188)) v
  select : ∀ op u, runSegment code op 6 (start+188) u =
    .read 4 (op.plus (u 9) 80) fun index =>
    .read 4 (op.plus (u 9) 84) fun segment =>
    .read 4 (op.plus (u 9) 12) fun total =>
      let v := nextStream op u index segment total
      .write 4 (op.plus (u 9) 80) (op.low (v 15)) <|
        if v 14 < v 13 then .tail (address (start+95)) v else .tail (address (start+194)) v
  last : ∀ op u, runSegment code op 2 (start+194) u =
    .tail (address (start+95)) (put u 14 (op.plus (u 13) 0))
  save : ∀ op u, runSegment code op 1 (start+95) u =
    .write 4 (op.plus (u 9) 88) (op.low (u 14)) (.tail (address (start+96)) u)
  more : ∀ op u, runSegment code op 2 (start+96) u =
    let v := put u 11 (op.subWord (u 11) (u 12))
    if v 11 = 0 then .tail (address (start+206)) v else .tail (address (start+98)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
