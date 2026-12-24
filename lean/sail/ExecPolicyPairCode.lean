import ExecPolicyVerifyRun

/-! EQUAL, BOOLAND and BOOLOR invoke the same two operand readers
  from different policy blocks. Both branch to the shared abort
  path immediately if their respective source is unavailable. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def args (op : Alu) (w : Registers) (offset : Nat) :=
  put (put (put w 12 (op.plus (w 2) offset)) 10 (op.plus (w 8) 0)) 11 (op.plus (w 19) 0)

structure Site (code : List Insn) (policy operand start offset : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 start w =
    runSegment code op 2 (start+3) (args op w offset)
  target : Replay.callTarget code (start+3) = some (address operand)
  room : address (start+5) < 2^64
  status : ∀ w, runSegment code rv 1 (start+5) w =
    if w 10 = 0 then .tail (address (policy+987)) w else .tail (address (start+6)) w

structure Code (code : List Insn) (policy operand start : Nat) : Prop where
  first : Site code policy operand start 16
  second : Site code policy operand (start+6) 560

def block (k : Nat) := if k = 2 then 489 else 223

structure Linked (text bytes : List Nat) (addr policy operand source : Nat) : Prop where
  equal : Code (loadLinked text 0) policy operand (policy+489)
  bool : Code (loadLinked text 0) policy operand (policy+223)
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  verify : VerifyCode (loadLinked text 0) policy operand
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ i : Fin 47,
    i.val = 2 ∨ i.val = 8 ∨ i.val = 9 → Target domain m policy i (block i.val)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
