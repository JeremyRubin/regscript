import ExecPolicyPairRun

/-! Both Boolean operators scan the first span to a decisive byte
  and share the same loop shape for evaluating the second span. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def leftNext (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 11) (2^64-1))) 12 (op.plus (w 12) 1)

structure LeftCode (code : List Insn) (loop stop one : Nat) : Prop where
  byte : ∀ op w, runSegment code op 2 loop w =
    .read 1 (op.plus (w 12) 0) fun b =>
      let t := put w 13 b
      if b ≠ 0 then .tail (address one) t else .tail (address (loop+2)) t
  next : ∀ op w, runSegment code op 3 (loop+2) w =
    let t := leftNext op w
    if t 11 ≠ 0 then .tail (address loop) t else .tail (address stop) t

def startRight (op : Alu) (w : Registers) (p : Nat) :=
  put (put w 11 p) 10 (op.plus (w 10) (2^64-1))

def rightByte (op : Alu) (w : Registers) (b : Nat) :=
  put (put w 14 b) 12 (op.ltU 0 b)

def rightNext (op : Alu) (w : Registers) :=
  let t := put w 13 (op.plus (w 10) 0)
  put (put t 10 (op.plus (w 10) (2^64-1))) 11 (op.plus (w 11) 1)

structure RightCode (code : List Insn) (policy first : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 first w =
    if w 10 = 0 then .tail (address (policy+907)) w else .tail (address (first+1)) w
  start : ∀ op w, runSegment code op 2 (first+1) w =
    .read 8 (op.plus (w 2) 560) fun p => .tail (address (first+3)) (startRight op w p)
  byte : ∀ op w, runSegment code op 3 (first+3) w =
    .read 1 (op.plus (w 11) 0) fun b =>
      let t := rightByte op w b
      if b ≠ 0 then .tail (address (policy+908)) t else .tail (address (first+6)) t
  next : ∀ op w, runSegment code op 4 (first+6) w =
    let t := rightNext op w
    if t 13 ≠ 0 then .tail (address (first+3)) t else .tail (address (first+10)) t
  done : ∀ w, runSegment code rv 1 (first+10) w = .tail (address (policy+908)) w

structure ShortCircuit (code : List Insn) (policy : Nat) : Prop where
  andEmpty : ∀ w, runSegment code rv 1 (policy+133) w =
    if w 11 = 0 then .tail (address (policy+907)) w else .tail (address (policy+134)) w
  andScan : LeftCode code (policy+134) (policy+139) (policy+896)
  andZero : ∀ w, runSegment code rv 1 (policy+139) w = .tail (address (policy+907)) w
  andRight : RightCode code policy (policy+896)
  orEmpty : ∀ w, runSegment code rv 1 (policy+732) w =
    if w 11 = 0 then .tail (address (policy+738)) w else .tail (address (policy+733)) w
  orScan : LeftCode code (policy+733) (policy+738) (policy+803)
  orOne : ∀ op w, runSegment code op 2 (policy+803) w =
    .tail (address (policy+908)) (put w 12 (op.plus 0 1))
  orRight : RightCode code policy (policy+738)
  zero : ∀ op w, runSegment code op 1 (policy+907) w =
    .tail (address (policy+908)) (put w 12 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
