import ExecPolicyByteState

/-! Each completed byte extends the same output prefix. Stores stay
  below both source descriptors and the policy return frame. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

structure Prefix (v : Registers) (m a : RAM) (out : Bytes) (n : Nat) : Prop where
  bound : n ≤ 520
  same : ∀ k, k < base v+16 ∨ base v+536 ≤ k → a k = m k
  bytes : ∀ j b, j < n → out[j]? = some b → readLE a 1 (base v+16+j) = b.toNat

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel i j : Nat} {xs ys : Bytes} {kind : Kind}

variable {out : Bytes} {n : Nat} {b : UInt8}

theorem Prefix.start (v : Registers) (m : RAM) (out : Bytes) : Prefix v m m out 0 :=
  ⟨by decide, fun _ _ => rfl, by intros; omega⟩

theorem Prefix.step (pre : Prefix v m a out n) (small : n < 520)
    (expected : out[n]? = some b) :
    Prefix v m (storeLE a 1 (base v+16+n) b.toNat) out (n+1) := by
  refine ⟨small, fun k away =>
    (store_outside _ _ _ _ _ (by omega)).trans (pre.same k away), ?_⟩
  intro j c before item
  by_cases last : j = n
  · subst j
    have eq := Option.some.inj (item.symm.trans expected)
    subst c
    exact read_store _ _ _ _ b.toNat_lt
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (pre.bytes j c (by omega) item)

theorem Prefix.keep (pre : Prefix v m a out n)
    (value : SourceOp.Borrow domain m i xs) (safe : Safe v i xs) :
    SourceOp.Borrow domain a i xs := by
  apply value.keep
  intro k lo hi
  have := safe (by omega)
  exact pre.same k (by omega)

theorem Prefix.active (pre : Prefix v m a out n) (live : Active domain v w pc m) :
    Active domain v w pc a :=
  live.keep (.refl _) fun k lo _ => pre.same k (by omega)

theorem Prefix.done (pre : Prefix v m a out out.length)
    (live : Frame domain v w pc a) (machine : w 8 = v 10) (dest : w 9 = v 13)
    (size : w 13 = out.length)
    (hit : Link.AtPC text domain s fuel (policy+746) w a) :
    Done text domain s v pc policy m out := by
  have := pre.bound
  have := live.stack.top
  have := live.stack.fits 2
  refine ⟨_, w, a, live, machine, dest, size, ⟨by omega,
    fun k lo hi => live.stack.mapped k (by omega) (by omega), ?_⟩, pre.same, hit⟩
  exact fun j b item => pre.bytes j b (List.getElem?_eq_some_iff.mp item).choose item

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
