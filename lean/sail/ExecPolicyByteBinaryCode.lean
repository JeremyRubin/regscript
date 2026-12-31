import ExecPolicyByteState
import Link.Memory

/-! Three specialized loops read the common prefix. The tail is
zero for AND and comes from the longer input for XOR and OR. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

open Verifier VM.CPolicyBytes

def binaryEntry (kind : Kind) : Nat :=
  match kind with
  | .xor => 684
  | .and => 494
  | _ => 698

def binaryStart (op : Alu) (w : Registers) (i j : Nat) :=
  let dst := op.plus (w 2) 16
  put (put (put (put w 14 i) 15 j) 16 dst) 17 (op.plus dst (w 12))

def binaryNext (op : Alu) (w : Registers) (x y b : Nat) :=
  let t := put (put (put w 5 x) 6 y) 5 b
  put (put (put t 16 (op.plus (w 16) 1)) 15 (op.plus (w 15) 1)) 14 (op.plus (w 14) 1)

def combine (kind : Kind) (op : Alu) (x y : Nat) :=
  match kind with
  | .xor => op.xor y x
  | .and => op.mask y x
  | _ => op.join y x

structure BinaryPath (code : List Insn) (policy : Nat) (kind : Kind) : Prop where
  empty : ∀ w, runSegment code rv 1 (policy + binaryEntry kind) w =
    if w 12 = 0 then .tail (address (policy+711)) w
    else .tail (address (policy + binaryEntry kind + 1)) w
  init : ∀ op w, runSegment code op 4 (policy + binaryEntry kind + 1) w =
    .read 8 (op.plus (w 2) 576) fun i =>
    .read 8 (op.plus (w 2) 560) fun j =>
      .tail (address (policy + binaryEntry kind + 5)) (binaryStart op w i j)
  step : ∀ op w, runSegment code op 8 (policy + binaryEntry kind + 5) w =
    .read 1 (op.plus (w 14) 0) fun x =>
    .read 1 (op.plus (w 15) 0) fun y =>
      let b := combine kind op x y
      let t := binaryNext op w x y b
      .write 1 (op.plus (w 16) 0) (op.byte b) <|
        if t 16 ≠ w 17 then .tail (address (policy + binaryEntry kind + 5)) t
        else .tail (address (policy + binaryEntry kind + 13)) t
  exit : kind ≠ .or → ∀ w, runSegment code rv 1 (policy + binaryEntry kind + 13) w =
    .tail (address (policy+711)) w

def fillArgs (op : Alu) (w : Registers) :=
  let dst := op.plus (w 2) 16
  let t := put (put w 10 dst) 10 (op.plus dst (w 12))
  put (put (put t 12 (op.minus (w 13) (w 12))) 11 (op.plus 0 0)) 18 (op.plus (w 13) 0)

def copyArgs (op : Alu) (w : Registers) (p : Nat) :=
  let dst := op.plus (w 2) 16
  let t := put (put w 11 p) 10 dst
  let t := put (put t 10 (op.plus dst (w 12))) 11 (op.plus p (w 12))
  put (put t 12 (op.minus (w 13) (w 12))) 18 (op.plus (w 13) 0)

structure BinaryCode (code : List Insn) (policy : Nat) : Prop where
  minimum : ∀ op w, runSegment code op 2 (policy+487) w =
    let t := put w 12 (op.plus (w 11) 0)
    if w 11 < w 10 then .tail (address (policy+490)) t else .tail (address (policy+489)) t
  right : ∀ op w, runSegment code op 1 (policy+489) w =
    .tail (address (policy+490)) (put w 12 (op.plus (w 10) 0))
  xor : ∀ op w, runSegment code op 2 (policy+490) w =
    let t := put w 14 (op.plus 0 37)
    if w 18 = t 14 then .tail (address (policy+684)) t else .tail (address (policy+492)) t
  mask : ∀ op w, runSegment code op 2 (policy+492) w =
    let t := put w 14 (op.plus 0 38)
    if w 18 ≠ t 14 then .tail (address (policy+698)) t else .tail (address (policy+494)) t
  path : ∀ kind, kind.binary = true → BinaryPath code policy kind
  equal : ∀ w, runSegment code rv 1 (policy+711) w =
    if w 12 ≥ w 13 then .tail (address (policy+766)) w else .tail (address (policy+712)) w
  tail : ∀ op w, runSegment code op 2 (policy+712) w =
    let t := put w 14 (op.plus 0 38)
    if w 18 ≠ t 14 then .tail (address (policy+754)) t else .tail (address (policy+714)) t
  fill : ∀ op w, runSegment code op 5 (policy+714) w =
    .tail (address (policy+719)) (fillArgs op w)
  memset : Replay.callTarget code (policy+719) = some (address 49153)
  filled : ∀ w, runSegment code rv 1 (policy+721) w = .tail (address (policy+765)) w
  longer : ∀ op w, runSegment code op 2 (policy+754) w =
    let t := put w 14 (op.plus (w 2) 576)
    if w 10 < w 11 then .tail (address (policy+757)) t else .tail (address (policy+756)) t
  other : ∀ op w, runSegment code op 1 (policy+756) w =
    .tail (address (policy+757)) (put w 14 (op.plus (w 2) 560))
  copy : ∀ op w, runSegment code op 6 (policy+757) w =
    .read 8 (op.plus (w 14) 0) fun p => .tail (address (policy+763)) (copyArgs op w p)
  memcpy : Replay.callTarget code (policy+763) = some (address 49152)
  resume : ∀ op w, runSegment code op 1 (policy+765) w =
    .tail (address (policy+766)) (put w 13 (op.plus (w 18) 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
