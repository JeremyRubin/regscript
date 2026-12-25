import ExecPolicyPackWordCode

/-! The compiler biased both length counters by minus two.
  Count one iteration per nonzero suffix of the magnitude. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy helper fuel p n j k : Nat} {work : Work} {xs out : Bytes}
  {x : UInt64} {format : UInt8}

def biased (n : Nat) := (2^64-2+n) % 2^64

def ordered (format : Nat) (xs : Bytes) :=
  if format = 1 then xs else xs.reverse

theorem ordered.length (f : Nat) (xs : Bytes) : (ordered f xs).length = xs.length := by
  unfold ordered
  split <;> simp

structure Emitting (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (f n j k : Nat) : Prop extends Active domain v w pc m where
  stop : w 5 = 2^64-2
  unit : w 16 = 1
  dst : w 17 = base v+560
  format : w 12 = f
  value : w 11 = n
  size : w 13 = j+k
  remaining : w 10 = biased k
  low : w 14 = j
  high : w 15 = biased (k+1)
  bound : j+k ≤ 8

theorem magnitude.cons {b : UInt8} {bs : Bytes}
    (eq : ReleaseWords.magnitudeLE n = b::bs) :
    n ≠ 0 ∧ n.toUInt8 = b ∧ ReleaseWords.magnitudeLE (n/256) = bs := by
  rw [ReleaseWords.magnitudeLE.eq_def] at eq
  split at eq
  · contradiction
  exact ⟨by assumption, List.cons.inj eq⟩

theorem magnitude.empty : ReleaseWords.magnitudeLE n = [] ↔ n = 0 := by
  rw [ReleaseWords.magnitudeLE.eq_def]
  split <;> simp_all

private theorem WordCode.countDigits (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+922) w m)
    (live : Active domain v w pc m)
    (part : w 13 = n) (size : w 10 = biased j)
    (eq : ReleaseWords.magnitudeLE n = xs) (someBytes : xs ≠ []) :
    ∃ t f, Active domain v t pc m ∧ t 10 = biased (j+xs.length) ∧ t 11 = w 11 ∧
      t 12 = w 12 ∧ Link.AtPC text domain s f (policy+925) t m := by
  induction xs generalizing n j fuel w with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨_, _, tail⟩ := magnitude.cons eq
    have high : counted rv w 13 = n/256 := by
      change w 13 >>> 8 = _
      rw [part, Nat.shiftRight_eq_div_pow]
    have count : counted rv w 10 = biased (j+1) := by
      change rv.plus (w 10) 1 = _
      rw [size]
      simp only [rv, add, biased]
      omega
    have keep : Preserved w (counted rv w) :=
      Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
    have next := code.count rv w
    dsimp only at next
    rw [high] at next
    have held := live.keep keep (fun _ _ _ => rfl)
    by_cases last : bs = []
    · rw [last] at tail ⊢
      rw [if_neg (fun ne => ne (magnitude.empty.mp tail))] at next
      exact ⟨_, _, held, count, rfl, rfl, hit.then_tail image (by decide) next⟩
    rw [if_pos (show n/256 ≠ 0 from fun h => last (tail.symm.trans (magnitude.empty.mpr h)))] at next
    obtain ⟨t, f, active, len, value, fmt, stop⟩ :=
      ih (hit.then_tail image (by decide) next) held high count tail last
    rw [List.length_cons, show j + (bs.length+1) = j+1+bs.length by omega]
    exact ⟨t, f, active, len, value, fmt, stop⟩

theorem WordCode.startDigits (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+920) w m)
    (active : Active domain v w pc m)
    (value : w 11 = x.toNat) (nz : x.toNat ≠ 0)
    (small : (ReleaseWords.magnitudeLE x.toNat).length ≤ 8) :
    ∃ t f, Emitting domain v t pc m (w 12) x.toNat 0 (ReleaseWords.magnitudeLE x.toNat).length ∧
      Link.AtPC text domain s f (policy+939) t m := by
  have init := code.init rv w
  rw [value, show rv.plus x.toNat 0 = x.toNat from Nat.mod_eq_of_lt x.toNat_lt] at init
  let u := put (put w 10 (rv.plus 0 (2^64-2))) 13 x.toNat
  have same : Preserved w u := Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
  obtain ⟨t, f, live, len, word, fmt, step⟩ := code.countDigits image
    (hit.then_tail image (by decide) init) (active.keep same (fun _ _ _ => rfl))
    (n := x.toNat) rfl (j := 0) rfl rfl (mt magnitude.empty.mp nz)
  rw [Nat.zero_add] at len
  have keep : Preserved t (beginWord rv t) := by
    unfold beginWord
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have := live.stack.top
  have := live.stack.fits 2
  refine ⟨_, _, ⟨live.keep keep (fun _ _ _ => rfl), rfl, rfl, ?_, fmt, word.trans value,
    ?_, len, rfl, ?_, by omega⟩, step.then_tail image (by decide) (code.begin rv t)⟩
  · change rv.plus (t 2) 560 = _
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (t 10) 2 = _
    rw [len]
    simp only [rv, add, biased]
    omega
  change rv.plus (t 10) 1 = _
  rw [len]
  simp only [rv, add, biased]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
