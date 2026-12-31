import ExecPolicyUnaryCode
import ExecPolicyVerifyRun

/-! SIZE peeks at one selector. Only the program-length case restores
  the saved registers before entering write_word. The ordinary case
  calls rs_operand and then write_word from inside the policy frame. -/
namespace RegScript.RV64.SailProof.PolicyOp.Size

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def AtWord (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc word : Nat) (m : RAM) (n : Nat) :=
  ∃ ret fuel t, Link.AtPC text domain s fuel word t m ∧ (∀ i, t i < 2^64) ∧
    t 1 = address ret ∧ t 10 = v 10 ∧ t 11 = v 13 ∧ t 12 = n ∧
    base v ≤ t 2 ∧ t 2 ≤ v 2 ∧
    ∀ {r ok back}, Batch.CallResult text domain back t ret r ok →
      (∀ k, t 2 ≤ k → k < v 2 → r k = m k) → Answer text domain back v pc r ok

def peek (op : Alu) (w : Registers) (p sel : Nat) :=
  put (put (put (put w 11 p) 11 (op.plus p (w 10))) 11 sel) 12 (op.plus 0 15)

structure Code (code : List Insn) (policy operand word : Nat) : Prop where
  check : ∀ op w, runSegment code op 3 (policy+333) w =
    .read 8 (op.plus (w 19) 8) fun len =>
    .read 8 (op.plus (w 19) 16) fun pos =>
      let t := put (put w 11 len) 10 pos
      if len ≤ pos then .tail (address (policy+463)) t else .tail (address (policy+336)) t
  select : ∀ op w, runSegment code op 5 (policy+336) w =
    .read 8 (op.plus (w 19) 0) fun p =>
    .read 1 (op.plus (op.plus p (w 10)) 0) fun b =>
      let t := peek op w p b
      if b ≠ t 12 then .tail (address (policy+463)) t else .tail (address (policy+341)) t
  program : ∀ op w, runSegment code op 3 (policy+341) w =
    let next := op.plus (w 10) 1
    .write 8 (op.plus (w 19) 16) next <|
    .read 8 (op.plus (w 8) 80) fun size =>
      .tail (address (policy+344)) (put (put w 10 next) 12 size)
  restore : ∀ op w, runSegment code op 9 (policy+344) w =
    Spill.restore op (w 2) (fun t =>
      .tail (address (policy+353)) (put t 2 (op.plus (t 2) 640))) slots (Unary.arguments op w)
  jump : Link.tailTarget code (policy+353) = some (address word)
  setup : ∀ op w, runSegment code op 5 (policy+463) w =
    runSegment code op 2 (policy+466) (verifyArgs op w)
  call : Replay.callTarget code (policy+466) = some (address operand)
  room : address (policy+468) < 2^64
  status : ∀ w, runSegment code rv 1 (policy+468) w =
    if w 10 = 0 then .tail (address (policy+897)) w else .tail (address (policy+469)) w
  load : ∀ op w, runSegment code op 1 (policy+469) w =
    .read 8 (op.plus (w 2) 24) fun n =>
      .tail (address (policy+470)) (put w 12 n)
  write : ∀ op w, runSegment code op 4 (policy+470) w =
    runSegment code op 2 (policy+472) (Unary.arguments op w)
  target : Replay.callTarget code (policy+472) = some (address word)
  resume : ∀ w, runSegment code rv 1 (policy+474) w = .tail (address (policy+897)) w

structure Linked (text bytes : List Nat) (addr policy operand source word : Nat) : Prop where
  code : Code (loadLinked text 0) policy operand word
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 11 333

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Size
