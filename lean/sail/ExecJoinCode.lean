import ExecExtensionFrame
import ExecPolicySizeTail
import ExecDebitWords
import Link.Memory

/-! A single unframed scalar uses the policy copy kernel. Vector JOIN
  first measures the spans and charges for the concatenation. Its second
  loop skips empty spans and reloads the count and length after memcpy. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

def readerArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 17)) 10 (op.plus (w 18) 0)

def segmentArgs (op : Alu) (w : Registers) :=
  let t := put w 14 (op.mask (w 10) 127)
  let t := put (put t 12 (op.plus (w 2) 1240)) 13 (op.plus (w 2) 2047)
  let t := put t 13 (op.plus (t 13) 1241)
  put (put t 10 (op.plus (t 8) 0)) 11 (op.plus (t 18) 0)

structure Calls (code : List Insn) (start byte segments writer : Nat) : Prop where
  read : ∀ op w, runSegment code op 2 (start+51) w =
    .tail (address (start+53)) (readerArgs op w)
  byteCall : Replay.callTarget code (start+53) = some (address byte)
  success : ∀ w, runSegment code rv 1 (start+55) w =
    if w 10 = 0 then .tail (address (start+530)) w else .tail (address (start+56)) w
  execute : ∀ op w, runSegment code op 2 (start+56) w =
    .read 1 (op.plus (w 2) 17) fun tag =>
      if w 19 = 0 then .tail (address (start+115)) (put w 10 tag)
      else .tail (address (start+58)) (put w 10 tag)
  one : ∀ op w, runSegment code op 2 (start+115) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 ≠ t 11 then .tail (address (start+140)) t else .tail (address (start+117)) t
  remaining : ∀ op w, runSegment code op 3 (start+117) w =
    .read 8 (op.plus (w 18) 8) fun len =>
    .read 8 (op.plus (w 18) 16) fun pos =>
      let t := put (put w 12 len) 11 pos
      if pos ≥ len then .tail (address (start+140)) t else .tail (address (start+120)) t
  peek : ∀ op w, runSegment code op 4 (start+120) w =
    .read 8 (op.plus (w 18) 0) fun p =>
    .read 1 (op.plus (op.plus p (w 11)) 0) fun b =>
      let t := put (put (put w 12 p) 11 (op.plus p (w 11))) 11 (op.signed 8 b)
      if op.signedKey (op.signed 8 b) < op.signedKey 0 then .tail (address (start+140)) t
      else .tail (address (start+124)) t
  parts : ∀ op w, runSegment code op 6 (start+140) w =
    .tail (address (start+146)) (segmentArgs op w)
  listCall : Replay.callTarget code (start+146) = some (address segments)
  writerCall : Replay.callTarget code (start+449) = some (address writer)
  back : ∀ op w, runSegment code op 1 (start+451) w = .tail (address (start+530)) w

structure CopyCode (code : List Insn) (start policy : Nat) : Prop where
  call : ∀ w,
    let t := put (put (put (put w 12 21) 10 (rv.plus (w 8) 0))
        11 (rv.plus (w 18) 0)) 13 (rv.plus (w 9) 0)
    runSegment code rv 6 (start+124) w =
      .tail (address policy) (put t 1 (address (start+130)))
  resume : ∀ w, runSegment code rv 1 (start+130) w = .tail (address (start+530)) w

def overhead (op : Alu) (w : Registers) (n tag : Nat) :=
  let t := put (put w 10 n) 19 (op.signed 8 tag)
  let t := put (put t 11 (op.left n 3)) 12 (srai (t 19) 63)
  put t 18 (op.mask (t 12) (t 11))

def initSum (op : Alu) (w : Registers) :=
  let first := op.plus (w 2) 1248
  let size := op.left (w 10) 4
  let t := put (put w 11 first) 12 size
  put t 12 (op.plus first size)

def addLength (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 13 n) 11 (op.plus (w 11) 16)) 18 (op.plus n (w 18))

def balance (op : Alu) (w : Registers) (left : Nat) :=
  let t := put (put w 11 left) 12 (op.plus (w 18) 7)
  put t 12 (op.right (t 12) 3)

def setup (op : Alu) (w : Registers) :=
  let t := put (put w 21 (op.plus 0 0)) 22 (op.plus 0 0)
  put (put t 23 (op.plus (w 2) 1248)) 24 (op.plus (w 2) 192)

def prefixArgs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 12 n) 11 (op.plus (w 24) (w 22))
  let t := put (put t 13 (op.right n 8)) 14 (op.right n 16)
  let t := put (put t 15 (op.right n 24)) 16 (op.right n 32)
  put (put t 17 (op.right n 40)) 5 (op.right n 48)

def afterPrefix (op : Alu) (w : Registers) :=
  put (put w 13 (op.right (w 12) 56)) 22 (op.plus (w 22) 8)

def advance (op : Alu) (w : Registers) :=
  let t := put (put w 22 (op.plus (w 11) (w 22))) 21 (op.plus (w 21) 1)
  put t 23 (op.plus (w 23) 16)

def output (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus (w 2) 192)) 10 (op.plus (w 8) 0)
  put (put t 11 (op.plus (w 9) 0)) 13 (op.plus (w 18) 0)

structure Code (code : List Insn) (start : Nat) : Prop where
  check : ∀ w, runSegment code rv 1 (start+148) w =
    if w 10 = 0 then .tail (address (start+530)) w else .tail (address (start+149)) w
  count : ∀ op w, runSegment code op 6 (start+149) w =
    .read 8 (op.plus (w 20) 0) fun n =>
    .read 1 (op.plus (w 2) 17) fun tag =>
      let t := overhead op w n tag
      if n = 0 then .tail (address (start+162)) t else .tail (address (start+155)) t
  first : ∀ op w, runSegment code op 3 (start+155) w =
    .tail (address (start+158)) (initSum op w)
  sum : ∀ op w, runSegment code op 4 (start+158) w =
    .read 8 (op.plus (w 11) 0) fun len =>
      let t := addLength op w len
      if t 11 ≠ t 12 then .tail (address (start+158)) t else .tail (address (start+162)) t
  limit : ∀ op w, runSegment code op 2 (start+162) w =
    let t := put w 11 (op.plus 0 520)
    if t 11 < t 18 then .tail (address (start+529)) t else .tail (address (start+164)) t
  fee : ∀ op w, runSegment code op 4 (start+164) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := balance op w left
      if t 11 < t 12 then .tail (address (start+529)) t else .tail (address (start+168)) t
  pay : ∀ op w, runSegment code op 5 (start+168) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := debitWords op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <| .tail (address (start+173)) t
  test : ∀ w, runSegment code rv 1 (start+173) w =
    if w 10 = 0 then .tail (address (start+445)) w else .tail (address (start+174)) w
  beginCopy : ∀ op w, runSegment code op 5 (start+174) w =
    .tail (address (start+208)) (setup op w)
  framed : ∀ op w, runSegment code op 1 (start+208) w =
    if op.signedKey (w 19) < op.signedKey 0 then .tail (address (start+179)) w
    else .tail (address (start+209)) w
  fields : ∀ op w, runSegment code op 8 (start+179) w =
    .read 8 (op.plus (w 23) 0) fun n =>
      .tail (address (start+187)) (prefixArgs op w n)
  storePrefix : ∀ op w, runSegment code op 10 (start+187) w =
    (.write 1 (op.plus (w 11) 0) (op.byte (w 12)) <|
    .write 1 (op.plus (w 11) 1) (op.byte (w 13)) <|
    .write 1 (op.plus (w 11) 2) (op.byte (w 14)) <|
    .write 1 (op.plus (w 11) 3) (op.byte (w 15)) <|
    .write 1 (op.plus (w 11) 4) (op.byte (w 16)) <|
    .write 1 (op.plus (w 11) 5) (op.byte (w 17)) <|
    .write 1 (op.plus (w 11) 6) (op.byte (w 5)) <|
    .write 1 (op.plus (w 11) 7) (op.byte (op.right (w 12) 56)) <|
      .tail (address (start+197)) (afterPrefix op w))
  empty : ∀ w, runSegment code rv 1 (start+197) w =
    if w 12 = 0 then .tail (address (start+211)) w else .tail (address (start+198)) w
  copy : ∀ op w, runSegment code op 2 (start+198) w =
    .read 8 (op.plus (w 23) (2^64-8)) fun p =>
      .tail (address (start+200)) (put (put w 11 p) 10 (op.plus (w 24) (w 22)))
  memcpy : Replay.callTarget code (start+200) = some (address 49152)
  resume : ∀ op w, runSegment code op 2 (start+202) w =
    .read 8 (op.plus (w 23) 0) fun n =>
    .read 8 (op.plus (w 20) 0) fun count =>
      .tail (address (start+204)) (put (put w 11 n) 10 count)
  next : ∀ op w, runSegment code op 4 (start+204) w =
    let t := advance op w
    if t 21 ≥ t 10 then .tail (address (start+445)) t else .tail (address (start+208)) t
  length : ∀ op w, runSegment code op 2 (start+209) w =
    .read 8 (op.plus (w 23) 0) fun n =>
      if n ≠ 0 then .tail (address (start+198)) (put w 12 n)
      else .tail (address (start+211)) (put w 12 n)
  skip : ∀ op w, runSegment code op 2 (start+211) w =
    .tail (address (start+204)) (put w 11 (op.plus 0 0))
  write : ∀ op w, runSegment code op 4 (start+445) w =
    .tail (address (start+449)) (output op w)
  zero : ∀ op w, runSegment code op 1 (start+529) w =
    .tail (address (start+530)) (put w 10 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
