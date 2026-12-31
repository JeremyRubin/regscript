import ExecExtensionWordCode

/-! TRIM reads both operands before altering the deque row. The static
whole-bank case initializes the front count and bypasses both calls. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

def slots : List (Nat × Nat) := [(1,40), (8,32), (9,24), (18,16)]

def row (op : Alu) (w : Registers) :=
  let t := put (put w 14 (op.left (w 13) 3)) 13 (op.left (w 13) 5)
  let t := put t 13 (op.minus (t 13) (t 14))
  put t 18 (op.plus (w 18) (t 13))

def args (op : Alu) (w : Registers) :=
  put (put (put w 12 (op.plus (w 2) 8)) 9 (op.plus (w 10) 0)) 8 (op.plus (w 11) 0)

def second (op : Alu) (w : Registers) :=
  put (put (put w 12 (op.plus (w 2) 0)) 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0)

def result (op : Alu) (w : Registers) (first cap : Nat) :=
  let t := put (put w 15 (op.signed 32 first)) 11 (op.signed 32 cap)
  let total := op.addWord (w 10) (w 13)
  let t := put (put t 12 total) 16 total
  let t := put (put t 13 (op.addWord (t 15) (w 13))) 15 (op.addWord (w 14) 0)
  put (put t 14 (op.subWord (w 14) total)) 10 (op.plus 0 1)

def wrap (op : Alu) (w : Registers) :=
  let t := put w 12 (op.xor (w 15) (w 12))
  let t := put t 12 (op.ltU (t 12) 1)
  let t := put t 13 (op.subWord (w 13) (w 11))
  let t := put t 12 (op.plus (t 12) (2^64-1))
  put t 12 (op.mask (t 12) (t 13))

structure Code (code : List Insn) (start word : Nat) : Prop where
  check : ∀ op w, runSegment code op 2 start w =
    let t := put w 13 (op.mask (w 12) 64)
    if t 13 ≠ 0 then .tail (address (start+46)) t else .tail (address (start+2)) t
  push : ∀ op v, runSegment code op 5 (start+2) v =
    let f := op.plus (v 2) (2^64-48)
    Spill.save op v f (.tail (address (start+7)) (put v 2 f)) slots
  bank : ∀ op w, runSegment code op 4 (start+7) w =
    .read 8 (op.plus (w 10) 344) fun pool =>
    .read 4 (op.plus pool 1540) fun size =>
      let t := put (put (put w 18 pool) 14 (op.signed 32 size)) 13 (op.mask (w 12) 63)
      if t 13 ≥ t 14 then .tail (address (start+39)) t else .tail (address (start+11)) t
  init : ∀ op w, runSegment code op 10 (start+11) w =
    let t := row op w
    .read 4 (op.plus (t 18) 12) fun n =>
    .write 8 (op.plus (w 2) 8) n <|
    .write 8 (op.plus (w 2) 0) 0 <|
      let u := put (put (put t 13 n) 15 (op.plus 0 127)) 14 (op.plus n 0)
      if u 15 < w 12 then .tail (address (start+36)) u else .tail (address (start+21)) u
  front : ∀ op w, runSegment code op 3 (start+21) w = .tail (address (start+24)) (args op w)
  firstCall : Replay.callTarget code (start+24) = some (address word)
  firstOK : ∀ w, runSegment code rv 1 (start+26) w =
    if w 10 = 0 then .tail (address (start+40)) w else .tail (address (start+27)) w
  back : ∀ op w, runSegment code op 3 (start+27) w = .tail (address (start+30)) (second op w)
  secondCall : Replay.callTarget code (start+30) = some (address word)
  secondOK : ∀ w, runSegment code rv 1 (start+32) w =
    if w 10 = 0 then .tail (address (start+40)) w else .tail (address (start+33)) w
  frontLimit : ∀ op w, runSegment code op 3 (start+33) w =
    .read 8 (op.plus (w 2) 8) fun f =>
    .read 4 (op.plus (w 18) 12) fun n =>
      let t := put (put w 13 f) 14 n
      if n < f then .tail (address (start+39)) t else .tail (address (start+36)) t
  backLimit : ∀ op w, runSegment code op 3 (start+36) w =
    .read 8 (op.plus (w 2) 0) fun b =>
      let t := put (put w 10 b) 11 (op.minus (w 14) (w 13))
      if t 11 ≥ b then .tail (address (start+48)) t else .tail (address (start+39)) t
  reject : ∀ w, runSegment code rv 1 (start+39) w = .tail (address (start+40)) (put w 10 0)
  pop : Link.Epilogue code (start+40) 48 slots
  invalid : ∀ w, runSegment code rv 2 (start+46) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 0) (runSegment code rv 0)
  update : ∀ op w, runSegment code op 11 (start+48) w =
    .read 4 (op.plus (w 18) 8) fun first =>
    .read 4 (op.plus (w 18) 4) fun cap =>
      let t := result op w first cap
      .write 4 (op.plus (w 18) 8) (op.low (t 13)) <|
      .write 4 (op.plus (w 18) 12) (op.low (t 14)) <|
        if t 15 = t 16 then .tail (address (start+60)) t else .tail (address (start+59)) t
  test : ∀ w, runSegment code rv 1 (start+59) w =
    if w 13 < w 11 then .tail (address (start+40)) w else .tail (address (start+60)) w
  finish : ∀ op w, runSegment code op 7 (start+60) w =
    let t := wrap op w
    .write 4 (op.plus (w 18) 8) (op.low (t 12)) (.tail (address (start+40)) t)

structure Route (code : List Insn) (start trim : Nat) : Prop where
  args : ∀ op w, runSegment code op 3 (start+394) w =
    .tail (address (start+397))
      (put (put (put w 12 (op.mask (w 10) 255)) 10 (op.plus (w 8) 0)) 11 (op.plus (w 18) 0))
  call : Replay.callTarget code (start+397) = some (address trim)
  resume : ∀ w, runSegment code rv 1 (start+399) w = .tail (address (start+502)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
