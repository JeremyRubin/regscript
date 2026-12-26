import ExecPolicyPairEqualCode
import ExecPolicyUnary
import Link.Compare

/-! Equal nonzero lengths call memcmp. Different lengths and two
  empty spans go directly to the same packed Boolean writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

structure EqualFinish (code : List Insn) (policy : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 (policy+355) w =
    if w 12 = 0 then .tail (address (policy+803)) w else .tail (address (policy+356)) w
  args : ∀ op w, runSegment code op 2 (policy+356) w =
    .read 8 (op.plus (w 2) 16) fun p =>
    .read 8 (op.plus (w 2) 560) fun q =>
      .tail (address (policy+358)) (put (put w 10 p) 11 q)
  target : Replay.callTarget code (policy+358) = some (address 49155)
  result : ∀ op w, runSegment code op 2 (policy+360) w =
    .tail (address (policy+908)) (put w 12 (op.ltU (w 10) 1))
  mismatch : ∀ op w, runSegment code op 1 (policy+907) w =
    .tail (address (policy+908)) (put w 12 (op.plus 0 0))
  matchEmpty : ∀ op w, runSegment code op 2 (policy+803) w =
    .tail (address (policy+908)) (put w 12 (op.plus 0 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
