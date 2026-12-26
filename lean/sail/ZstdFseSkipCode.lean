import ZstdFseSkipState

/-! The zero-frequency loop has one optional byte load. Its two
  exhaustion branches skip the instruction that clears a1, since a1
  is already zero. Alphabet overflow uses the ordinary failure entry. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

def skipLoad (op : Alu) (w : Registers) (x : Nat) :=
  let t := put (put (put w 11 x) 9 (op.plus (w 9) (2^64-1))) 21 (op.plus (w 21) 1)
  let high := op.leftWord x (w 30)
  put (put (put t 11 high) 18 (op.join high (w 18))) 30 (op.join (w 30) 8)

def skipCount (op : Alu) (w : Registers) :=
  let field := op.mask (w 18) 3
  put (put w 11 field) 22 (op.addWord field (w 22))

def skipShift (op : Alu) (w : Registers) :=
  put (put w 30 (op.addWord (w 30) (2^64-2))) 18 (op.shift (w 18) 2)

structure SkipCode (code : List Insn) (start : Nat) : Prop where
  cached : ∀ op w, runSegment code op 1 (start+166) w =
    (if w 5 < w 30 then .tail (address (start+176)) w
     else .tail (address (start+167)) w)
  empty : ∀ op w, runSegment code op 2 (start+167) w =
    let t := put w 11 (op.plus 0 0)
    if w 9 = 0 then .tail (address (start+21)) t else .tail (address (start+169)) t
  null : ∀ op w, runSegment code op 1 (start+169) w =
    (if w 21 = 0 then .tail (address (start+21)) w else .tail (address (start+170)) w)
  load : ∀ op w, runSegment code op 6 (start+170) w =
    .read 1 (op.plus (w 21) 0) fun x => .tail (address (start+176)) (skipLoad op w x)
  count : ∀ op w, runSegment code op 3 (start+176) w =
    let t := skipCount op w
    if t 22 ≥ w 15 then .tail (address (start+20)) t else .tail (address (start+179)) t
  shift : ∀ op w, runSegment code op 3 (start+179) w =
    let t := skipShift op w
    if w 11 = w 6 then .tail (address (start+166)) t else .tail (address (start+182)) t
  done : ∀ op w, runSegment code op 1 (start+182) w = .tail (address (start+163)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
