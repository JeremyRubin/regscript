import ExecPolicyPairRun

/-! The two first-operand loops use different index registers. Both
  second-operand loops have the same shape at different addresses.
  The packed pool pointer skips the flat negative-zero test. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

inductive Test where
  | andLeft
  | orLeft
  | right

def Test.index : Test → Nat
  | .andLeft => 12
  | .orLeft => 15
  | .right => 13

def Test.size : Test → Nat
  | .andLeft | .orLeft => 13
  | .right => 10

def Test.load (test : Test) (op : Alu) (w : Registers) (b : Nat) :=
  let addr := op.plus (w 14) (w test.index)
  let next := op.plus (w test.index) 1
  match test with
  | .andLeft => put (put (put w 16 addr) 16 b) 12 next
  | .orLeft => put (put (put w 12 addr) 17 b) 15 next
  | .right => put (put (put w 12 addr) 16 b) 13 next

def Test.count : Test → Nat
  | .andLeft => 1
  | .orLeft | .right => 2

def Test.one (test : Test) (op : Alu) (w : Registers) :=
  match test with
  | .andLeft => w
  | .orLeft | .right => put w 12 (op.plus 0 1)

structure ScanCode (code : List Insn) (test : Test) (loop onZero onOne : Nat) : Prop where
  limit : ∀ w, runSegment code rv 1 loop w =
    if w test.size = w test.index then .tail (address onZero) w else .tail (address (loop+1)) w
  byte : ∀ op w, runSegment code op 4 (loop+1) w =
    .read 1 (op.plus (op.plus (w 14) (w test.index)) 0) fun b =>
      let t := test.load op w b
      if b = 0 then .tail (address loop) t else .tail (address (loop+5)) t
  packed : ∀ op w, runSegment code op test.count (loop+5) w =
    let t := test.one op w
    if w 11 ≠ 0 then .tail (address onOne) t else .tail (address (loop+5+test.count)) t

def startAnd (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus 0 0)) 15 (op.plus 0 128)

def startOr (op : Alu) (w : Registers) :=
  put (put w 15 (op.plus 0 0)) 16 (op.plus 0 128)

def startRight (op : Alu) (w : Registers) (p : Nat) :=
  put (put (put w 13 (op.plus 0 0)) 14 p) 15 (op.plus 0 128)

structure RightCode (code : List Insn) (policy first loop : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 first w =
    if w 10 = 0 then .tail (address (policy+958)) w else .tail (address (first+1)) w
  start : ∀ op w, runSegment code op 4 (first+1) w =
    .read 8 (op.plus (w 2) 560) fun p => .tail (address (loop+1)) (startRight op w p)
  scan : ScanCode code .right loop (policy+958) (policy+959)

structure ShortCircuit (code : List Insn) (policy : Nat) : Prop where
  andEmpty : ∀ w, runSegment code rv 1 (policy+203) w =
    if w 13 = 0 then .tail (address (policy+958)) w else .tail (address (policy+204)) w
  andStart : ∀ op w, runSegment code op 3 (policy+204) w =
    .tail (address (policy+329)) (startAnd op w)
  andScan : ScanCode code .andLeft (policy+328) (policy+958) (policy+336)
  andRight : RightCode code policy (policy+336) (policy+679)
  orEmpty : ∀ w, runSegment code rv 1 (policy+875) w =
    if w 13 = 0 then .tail (address (policy+943)) w else .tail (address (policy+876)) w
  orStart : ∀ op w, runSegment code op 3 (policy+876) w =
    .tail (address (policy+880)) (startOr op w)
  orScan : ScanCode code .orLeft (policy+879) (policy+943) (policy+959)
  orRight : RightCode code policy (policy+943) (policy+948)
  zero : ∀ op w, runSegment code op 1 (policy+958) w =
    .tail (address (policy+959)) (put w 12 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
