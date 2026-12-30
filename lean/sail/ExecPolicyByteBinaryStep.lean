import ExecPolicyByteBinaryLoop

/-! The three loops share an invariant and stop at the shorter length.
  Each path rejoins the length check, even for an empty input. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j k : Nat} {xs ys : Bytes} {kind : Kind}

private theorem BinaryPath.loop (path : BinaryPath (loadLinked text 0) policy kind)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy + binaryEntry kind + 5) w a)
    (state : BinaryLoop domain v w pc m i j xs ys k)
    (pre : Prefix v m a (kind.output xs ys) k)
    (binary : kind.binary = true)
    (remaining : Nat) (count : min xs.length ys.length = k+(remaining+1)) :
    ∃ n t z, Ready domain v t pc m i j xs ys ∧ t 12 = min xs.length ys.length ∧
      Prefix v m z (kind.output xs ys) (min xs.length ys.length) ∧
      Link.AtPC text domain s n (policy + binaryEntry kind + 13) t z := by
  induction remaining generalizing fuel w a k with
  | _ =>
    obtain ⟨n, t, z, next, bytes, branch⟩ :=
      path.advance image hit state pre binary (by omega)
    first
    | rw [if_pos (by omega)] at branch
      rw [show k+1 = min xs.length ys.length by omega] at bytes
      exact ⟨_, _, _, next.toReady, next.common, bytes, branch⟩
    | rename_i remaining ih
      rw [if_neg (by omega)] at branch
      exact ih branch next bytes (by omega)

theorem BinaryPath.run (path : BinaryPath (loadLinked text 0) policy kind)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy + binaryEntry kind) w m)
    (ready : Ready domain v w pc m i j xs ys) (common : w 12 = min xs.length ys.length)
    (binary : kind.binary = true) :
    ∃ n t z, Ready domain v t pc m i j xs ys ∧ t 12 = min xs.length ys.length ∧
      Prefix v m z (kind.output xs ys) (min xs.length ys.length) ∧
      Link.AtPC text domain s n (policy+691) t z := by
  have branch := path.empty w
  rw [common] at branch
  have bytes := Prefix.start v m (kind.output xs ys)
  cases n : min xs.length ys.length with
  | zero =>
    rw [if_pos n] at branch
    exact ⟨_, _, _, ready, common.trans n, bytes, hit.then_tail image (k := 1) (by decide) branch⟩
  | succ left =>
    rw [if_neg (by omega)] at branch
    have start := path.start image (hit.then_tail image (k := 1) (by decide) branch) ready
    obtain ⟨_, t, _, live, len, pre, exit⟩ :=
      path.loop image start (ready.start common) bytes binary left (by omega)
    rw [n] at len pre
    by_cases join : kind = .or
    · subst kind
      exact ⟨_, _, _, live, len, pre, exit⟩
    exact ⟨_, _, _, live, len, pre, exit.then_tail image (k := 1) (by decide) (path.exit join t)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
