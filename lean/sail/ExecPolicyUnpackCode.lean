import ExecPolicyUnpackHelpers
import ExecPolicyPairMemory
import ExecPolicySizeTail
import Link.Memory

/-! UNPACK accepts two unsigned byte orders and one canonical signed
  encoding. Each successful conversion reaches the same debit and
  write_word call with its value in s2 and its price in a0. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

def init (op : Alu) (w : Registers) (p : Nat) :=
  let t := put (put (put w 11 (op.plus 0 0)) 18 (op.plus 0 0)) 13 p
  let t := put (put t 14 (op.plus (w 14) (2^64-1))) 15 (op.plus 0 (2^64-1))
  put t 10 (op.plus 0 1)

def advance (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left (w 18) 8
  let t := put (put (put w 16 (op.plus (w 13) (w 16))) 16 b) 18 hi
  let t := put (put t 14 (op.plus (w 14) (2^64-1))) 18 (op.join hi b)
  put t 11 (op.plus (w 11) 1)

structure Unsigned (code : List Insn) (policy : Nat) : Prop where
  width : ∀ w, runSegment code rv 3 (policy+555) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := put (put w 14 len) 10 8
      if 8 < len then .tail (address (policy+875)) t else .tail (address (policy+558)) t
  empty : ∀ w, runSegment code rv 1 (policy+558) w =
    if w 14 = 0 then .tail (address (policy+1062)) w else .tail (address (policy+559)) w
  zero : ∀ w, runSegment code rv 2 (policy+1062) w =
    .tail (address (policy+1064)) (put (put w 18 0) 10 1)
  begin : ∀ op w, runSegment code op 7 (policy+559) w =
    .read 8 (op.plus (w 2) 16) fun p => .tail (address (policy+573)) (init op w p)
  index : ∀ op w, runSegment code op 2 (policy+573) w =
    let t := put w 16 (op.plus (w 14) 0)
    if w 12 = w 10 then .tail (address (policy+566)) t else .tail (address (policy+575)) t
  forward : ∀ op w, runSegment code op 2 (policy+575) w =
    .tail (address (policy+566)) (put w 16 (op.plus (w 11) 0))
  byte : ∀ op w, runSegment code op 7 (policy+566) w =
    .read 1 (op.plus (op.plus (w 13) (w 16)) 0) fun b =>
      let t := advance op w b
      if t 14 = w 15 then .tail (address (policy+1064)) t else .tail (address (policy+573)) t

def decodeArgs (op : Alu) (w : Registers) (p n : Nat) :=
  let t := put (put (put w 19 p) 20 n) 12 (op.plus (w 2) 560)
  put (put t 10 (op.plus p 0)) 11 (op.plus n 0)

def encodeArgs (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 18 n) 10 (op.plus (w 2) 576)) 11 (op.plus n 0)

def priceRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 10 n) 10 (op.ltU n 9)
  let t := put t 10 (op.xor (t 10) 1)
  put t 10 (op.plus (t 10) 1)

structure Signed (code : List Insn) (policy decode encode : Nat) : Prop where
  read : ∀ op w, runSegment code op 5 (policy+917) w =
    .read 8 (op.plus (w 2) 16) fun p =>
    .read 8 (op.plus (w 2) 24) fun n => .tail (address (policy+922)) (decodeArgs op w p n)
  first : Replay.callTarget code (policy+922) = some (address decode)
  valid : ∀ w, runSegment code rv 1 (policy+924) w =
    if w 10 = 0 then .tail (address (policy+876)) w else .tail (address (policy+925)) w
  word : ∀ op w, runSegment code op 3 (policy+925) w =
    .read 8 (op.plus (w 2) 560) fun n => .tail (address (policy+928)) (encodeArgs op w n)
  second : Replay.callTarget code (policy+928) = some (address encode)
  check : ∀ w, runSegment code rv 1 (policy+930) w =
    if w 10 ≠ w 20 then .tail (address (policy+875)) w else .tail (address (policy+931)) w
  empty : ∀ w, runSegment code rv 1 (policy+931) w =
    if w 20 = 0 then .tail (address (policy+1063)) w else .tail (address (policy+932)) w
  zero : ∀ w, runSegment code rv 1 (policy+1063) w = .tail (address (policy+1064)) (put w 10 1)
  args : ∀ op w, runSegment code op 3 (policy+932) w =
    .tail (address (policy+935)) (put (put (put w 10 (op.plus (w 2) 576))
      11 (op.plus (w 19) 0)) 12 (op.plus (w 20) 0))
  target : Replay.callTarget code (policy+935) = some (address 49155)
  test : ∀ w, runSegment code rv 1 (policy+937) w =
    if w 10 ≠ 0 then .tail (address (policy+875)) w else .tail (address (policy+938)) w
  cost : ∀ op w, runSegment code op 5 (policy+938) w =
    .read 8 (op.plus (w 2) 24) fun n => .tail (address (policy+1064)) (priceRegs op w n)

def paid (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 12 (op.signed 32 spent)) 11 (op.subWord (w 11) (w 10))
  put t 10 (op.plus (t 12) (w 10))

structure Finish (code : List Insn) (policy word : Nat) : Prop where
  balance : ∀ op w, runSegment code op 2 (policy+1064) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := put w 11 left
      if left < w 10 then .tail (address (policy+875)) t else .tail (address (policy+1066)) t
  debit : ∀ op w, runSegment code op 5 (policy+1066) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := paid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
      .tail (address (policy+1071)) t
  args : ∀ op w, runSegment code op 3 (policy+1071) w =
    .tail (address (policy+1074)) (put (Unary.arguments op w) 12 (op.plus (w 18) 0))
  target : Replay.callTarget code (policy+1074) = some (address word)
  resume : ∀ w, runSegment code rv 1 (policy+1076) w = .tail (address (policy+876)) w

structure Code (code : List Insn) (policy decode encode word : Nat) : Prop where
  select : ∀ w, runSegment code rv 1 (policy+554) w =
    if w 12 = 0 then .tail (address (policy+917)) w else .tail (address (policy+555)) w
  unsigned : Unsigned code policy
  signed : Signed code policy decode encode
  finish : Finish code policy word

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack
