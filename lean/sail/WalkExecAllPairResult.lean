import WalkExecAllPairModel
import WalkExecAllState
import ExecPolicyPairEqual
import ExecPolicyPairBool
import ExecPolicyPairShort
import Link.Memory

/-! Once both reads succeed the length bounds determine the exact
  fee. Only EQUAL with two nonempty operands of equal length calls
  out to the host before reaching the Boolean writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {s : Cpu} {w t : Registers} {m : RAM} {kind : UInt8} {work : Work} {policy : Nat}

variable {xs ys : Bytes} {putBool fuel i j : Nat}

theorem pairResult
    (equal : PolicyOp.Pair.EqualCode (loadLinked e.text 0) policy)
    (finish : PolicyOp.Pair.EqualFinish (loadLinked e.text 0) policy)
    (logic : PolicyOp.Pair.BoolCode (loadLinked e.text 0) policy)
    (scan : PolicyOp.Pair.ShortCircuit (loadLinked e.text 0) policy)
    (unary : PolicyOp.Unary.Code (loadLinked e.text 0) policy putBool)
    (layout : PolicyOp.Layout (loadLinked e.text 0) policy)
    (image : Link.Image e.text) (pair : kind = 2 ∨ kind = 8 ∨ kind = 9)
    (tag : t 12 = kind.toNat)
    (active : PolicyOp.Active e.domain t w (e.start+538) m)
    (data : PolicyOp.VerifyMachine e.domain t m work)
    (left : PolicyOp.Pair.Span e.domain t m 16 i xs)
    (right : PolicyOp.Pair.Span e.domain t m 560 j ys)
    (hit : Link.AtPC e.text e.domain s fuel (policy+PolicyOp.Pair.block kind.toNat+12) w m)
    (x : xs.length ≤ 520) (y : ys.length ≤ 520) :
    if work.remaining.toNat < pairCost kind xs ys then
      PolicyOp.Answer e.text e.domain s t (e.start+538) m false
    else
      Link.ThroughMemory e.text e.domain (fun back =>
        PolicyOp.Unary.AtPut e.text e.domain back t (e.start+538) policy putBool
          (receipt t m (bodyCost work (pairCost kind xs ys))) (pairBit kind xs ys)) s := by
  by_cases eq : kind = 2
  · subst kind
    have result := equal.run finish unary layout image hit active data left right (by omega)
    simp only [pairCost, pairBit, ↓reduceIte] at result ⊢
    split
    · rename_i short
      rw [if_pos short] at result
      exact result
    rename_i funded
    rw [if_neg funded] at result
    rcases result with direct | ⟨_, u, reached, call, resume⟩
    · exact .done direct
    exact .compare reached call fun back r ready mem regs value =>
      .done (resume back r ready mem regs value)
  have offset : PolicyOp.Pair.block kind.toNat = 175 := by
    rcases pair with rfl | rfl | rfl
    · contradiction
    · rfl
    rfl
  have andOp : t 12 = 8 ↔ kind = 8 := by
    rw [tag]
    rcases pair with rfl | rfl | rfl <;> decide
  rw [offset] at hit
  have result := logic.charge layout image hit active data left right (by omega)
  simp only [pairCost, pairBit, eq, ↓reduceIte]
  split
  · rename_i short
    rw [if_pos short] at result
    exact result
  rename_i funded
  rw [if_neg funded] at result
  obtain ⟨u, ready, next⟩ := result
  have out := scan.run unary image next ready.toActive ready.first ready.second
    ready.leftSize ready.rightSize ready.ptr (by rw [ready.pool]; exact ready.data.packed)
  simp only [andOp] at out
  exact .done out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
