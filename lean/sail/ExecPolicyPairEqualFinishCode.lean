import ExecPolicyPairEqualCode
import ExecPolicyUnary
import Link.Compare

/-! Equal nonzero lengths call memcmp. Different lengths and two
  empty spans go directly to the same packed Boolean writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

structure EqualFinish (code : List Insn) (policy : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 (policy+378) w =
    if w 12 = 0 then .tail (address (policy+596)) w else .tail (address (policy+379)) w
  args : ∀ op w, runSegment code op 2 (policy+379) w =
    .read 8 (op.plus (w 2) 16) fun p =>
    .read 8 (op.plus (w 2) 576) fun q =>
      .tail (address (policy+381)) (put (put w 10 p) 11 q)
  target : Replay.callTarget code (policy+381) = some (address 49155)
  result : ∀ op w, runSegment code op 2 (policy+383) w =
    .tail (address (policy+1022)) (put w 12 (op.ltU (w 10) 1))
  mismatch : ∀ op w, runSegment code op 2 (policy+732) w =
    .tail (address (policy+1022)) (put w 12 (op.plus 0 0))
  matchEmpty : ∀ op w, runSegment code op 2 (policy+596) w =
    .tail (address (policy+1022)) (put w 12 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
