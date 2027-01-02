import ExecHashPathRead

/-! Node selector 255 takes one node from the stream. The other
  selectors call rs_source. Both paths then read the entire sibling
  interval with a single rs_take. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

def pathMask (op : Alu) (hi : Nat) :=
  op.right (op.plus 0 (2^64-1)) (op.xor (op.left hi 3) 56 % 64)

def pathLimit (op : Alu) (w : Registers) (packed : Nat) :=
  let hi := op.right packed 5
  let shift := op.left hi 3
  let t := put (put (put w 10 packed) 22 hi) 11 shift
  let t := put (put t 11 (op.xor shift 56)) 12 (op.plus 0 (2^64-1))
  put t 11 (pathMask op hi)

def pathDecode (op : Alu) (w : Registers) (sel mode : Nat) :=
  let lo := op.mask (w 10) 31
  let t := put (put (put w 11 sel) 21 mode) 10 lo
  put (put t 12 (op.plus 0 255)) 18 (op.plus lo 1)

def pathTake (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 9) 40)) 12 (op.plus (w 2) 128)
  put t 11 (op.plus (w 18) 0)

def pathSiblings (op : Alu) (w : Registers) :=
  let depth := op.mask (w 21) 127
  let t := put (put w 20 depth) 10 (op.plus (w 9) 40)
  put (put t 11 (op.mul depth (w 18))) 12 (op.plus (w 2) 112)

structure PathNodeCode (code : List Insn) (start source take : Nat) : Prop where
  limit : ∀ op w, runSegment code op 7 (start+226) w =
    .read 1 (op.plus (w 2) 111) fun packed =>
      let t := pathLimit op w packed
      if t 11 < w 19 then .tail (address (start+400)) t else .tail (address (start+233)) t
  select : ∀ op w, runSegment code op 6 (start+233) w =
    .read 1 (op.plus (w 2) 110) fun sel =>
    .read 1 (op.plus (w 2) 167) fun mode =>
      let t := pathDecode op w sel mode
      if sel = t 12 then .tail (address (start+360)) t else .tail (address (start+239)) t
  sourceSetup : ∀ op w, runSegment code op 2 (start+239) w =
    .tail (address (start+241)) (put (put w 12 (op.plus (w 2) 128)) 10 (op.plus (w 9) 0))
  sourceCall : Replay.callTarget code (start+241) = some (address source)
  sourceCheck : ReadCheck code (start+243) (start+401)
  jump : ∀ w, runSegment code rv 1 (start+244) w = .tail (address (start+366)) w
  streamSetup : ∀ op w, runSegment code op 3 (start+360) w =
    .tail (address (start+363)) (pathTake op w)
  streamCall : Replay.callTarget code (start+363) = some (address take)
  streamCheck : ReadCheck code (start+365) (start+401)
  size : ∀ op w, runSegment code op 2 (start+366) w =
    .read 8 (op.plus (w 2) 136) fun len =>
      let t := put w 10 len
      if len ≠ w 18 then .tail (address (start+400)) t else .tail (address (start+368)) t
  siblingSetup : ∀ op w, runSegment code op 4 (start+368) w =
    .tail (address (start+372)) (pathSiblings op w)
  siblingCall : Replay.callTarget code (start+372) = some (address take)
  siblingCheck : ReadCheck code (start+374) (start+401)

structure PathArgs (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (index width size : Nat) (mode : UInt8) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  len : w 18 = size
  idx : w 19 = index
  high : w 22 = width-1
  flags : w 21 = mode.toNat

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
