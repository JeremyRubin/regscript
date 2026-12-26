import ExecPolicyByteBinaryStep

/-! XOR, AND and OR stop at the longer input length. An empty
  result skips the entire loop, including both pointer loads. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j k : Nat} {xs ys : Bytes} {kind : Kind}

private theorem BinaryCode.loop (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+605) w a)
    (state : BinaryLoop domain v w pc m i j xs ys k)
    (pre : Prefix v m a (kind.output xs ys) k)
    (op : v 12 = kind.code.toNat) (binary : kind.binary = true)
    (remaining : Nat) (count : max xs.length ys.length = k+(remaining+1)) :
    Done text domain s v pc policy m (kind.output xs ys) := by
  have size : (kind.output xs ys).length = max xs.length ys.length := by
    rw [output_length, if_pos binary]
  induction remaining generalizing fuel w a k with
  | _ =>
    obtain ⟨n, t, z, next, bytes, branch⟩ :=
      code.step image hit state pre op binary (by omega)
    first
    | rw [if_pos (by omega)] at branch
      rw [show k+1 = (kind.output xs ys).length by omega] at bytes
      exact bytes.done (bytes.active next.toActive) (next.size.trans size.symm) branch
    | rename_i remaining ih
      rw [if_neg (by omega)] at branch
      exact ih branch next bytes (by omega)

theorem BinaryCode.run (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+588) w m)
    (ready : Ready domain v w pc m i j xs ys)
    (op : v 12 = kind.code.toNat) (binary : kind.binary = true) :
    Done text domain s v pc policy m (kind.output xs ys) := by
  have branch := code.empty w
  rw [ready.size] at branch
  have bytes := Prefix.start v m (kind.output xs ys)
  cases n : max xs.length ys.length with
  | zero =>
    rw [if_pos n] at branch
    have size : (kind.output xs ys).length = 0 := by rw [output_length, if_pos binary, n]
    rw [← size] at bytes
    exact bytes.done ready.toActive (ready.size.trans (n.trans size.symm))
      (hit.then_tail image (by decide) branch)
  | succ left =>
    rw [if_neg (by omega)] at branch
    have start := code.start image (hit.then_tail image (by decide) branch) ready
    exact code.loop image start ready.start bytes op binary left (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
