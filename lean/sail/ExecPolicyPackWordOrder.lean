import ExecPolicyPackWordEmit

/-! In little endian order the next store precedes the remaining
  span. In big endian order it follows that span. Each newly
  produced byte therefore survives all later writes. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy helper fuel p n j k : Nat} {work : Work} {xs out : Bytes}
  {x : UInt64} {format : UInt8}

variable {f : Nat} {b : UInt8} {a : RAM}

def firstByte (v : Registers) (f j : Nat) := base v+560+(if f = 1 then j else 0)

private theorem ordered.extend
    (stack : Stack domain v pc) (small : j+(xs.length+1) ≤ 8)
    (read : SourceOp.Borrow domain a (firstByte v f (j+1)) (ordered f xs))
    (stored : readLE a 1 (base v+560+(if f = 1 then j else xs.length)) = b.toNat) :
    SourceOp.Borrow domain a (firstByte v f j) (ordered f (b::xs)) := by
  have := stack.top
  have := stack.fits 2
  refine ⟨?_, ?_, ?_⟩
  · rw [ordered.length, List.length_cons]
    unfold firstByte
    split <;> omega
  · intro i lo hi
    rw [ordered.length, List.length_cons] at hi
    unfold firstByte at lo hi
    split at lo <;> exact stack.mapped i (by omega) (by split at hi <;> omega)
  unfold firstByte ordered at read ⊢
  by_cases little : f = 1
  · rw [if_pos little] at stored
    rw [if_pos little, if_pos little] at read ⊢
    rintro (_|i) c found
    · cases found
      exact stored
    rw [show base v+560+j+(i+1) = base v+560+(j+1) + i by omega]
    exact read.bytes i c found
  rw [if_neg little] at stored
  rw [if_neg little, if_neg little] at read ⊢
  rw [List.reverse_cons]
  intro i c found
  by_cases earlier : i < xs.reverse.length
  · rw [List.getElem?_append_left earlier] at found
    exact read.bytes i c found
  rw [List.getElem?_append_right (by omega), List.length_reverse] at found
  have h := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_reverse] at earlier
  simp only [List.length_cons, List.length_nil] at h
  have eq : i = xs.length := by omega
  rw [eq, Nat.sub_self] at found
  have bc : b = c := Option.some.inj found
  rw [eq, ← bc]
  exact stored

private theorem WordCode.order (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if xs.length = 0 then policy+1135 else policy+939) w m)
    (cur : Emitting domain v w pc m f n j xs.length) (digits : ReleaseWords.magnitudeLE n = xs) :
    let p := firstByte v f j
    ∃ k t z, Active domain v t pc z ∧ t 13 = j+xs.length ∧
      (∀ i, i < p ∨ p+xs.length ≤ i → z i = m i) ∧
      SourceOp.Borrow domain z p (ordered f xs) ∧ Link.AtPC text domain s k (policy+1135) t z := by
  induction xs generalizing n j fuel w m with
  | nil =>
    rw [List.length_nil, if_pos rfl] at hit
    have := cur.stack.top
    have := cur.stack.fits 2
    have := cur.bound
    refine ⟨_, _, m, cur.toActive, cur.size, fun _ _ => rfl, ⟨?_, ?_, ?_⟩, hit⟩
    · rw [ordered.length, List.length_nil]
      unfold firstByte
      split <;> omega
    · rw [ordered.length]
      exact fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)
    simp [ordered]
  | cons b bs ih =>
    obtain ⟨_, eq, tail⟩ := magnitude.cons digits
    subst b
    rw [if_neg (by simp)] at hit
    have small := cur.bound
    rw [List.length_cons] at small
    obtain ⟨u, g, live, next⟩ := code.digit image hit (k := bs.length) cur
    obtain ⟨l, t, z, active, size, same, result, done⟩ := ih next live tail
    refine ⟨l, t, z, active, size.trans (by rw [List.length_cons]; omega), ?_,
      ordered.extend cur.stack small result ?_, done⟩
    · intro i away
      rw [List.length_cons] at away
      unfold firstByte at same away
      by_cases little : f = 1
      · rw [if_pos little] at same away
        rw [if_pos little] at same
        exact (same i (by omega)).trans (store_outside _ _ _ _ _ (by omega))
      rw [if_neg little] at same away
      rw [if_neg little] at same
      exact (same i (by omega)).trans (store_outside _ _ _ _ _ (by omega))
    refine (read_same _ _ ?_).trans (read_store m 1 _ _ n.toUInt8.toNat_lt)
    intro i lo hi
    apply same
    by_cases little : f = 1 <;> simp only [firstByte, little, ↓reduceIte] at lo hi ⊢ <;> omega

theorem WordCode.unsigned (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+920) w m)
    (active : Active domain v w pc m) (value : w 11 = x.toNat) (nz : x.toNat ≠ 0) :
    let out := ordered (w 12) (ReleaseWords.magnitudeLE x.toNat)
    ∃ k t z, Active domain v t pc z ∧ t 13 = out.length ∧
      (∀ i, i < base v+560 ∨ base v+569 ≤ i → z i = m i) ∧
      SourceOp.Borrow domain z (base v+560) out ∧ Link.AtPC text domain s k (policy+1135) t z := by
  have fits (k y : Nat) (small : y < 256^k) : (ReleaseWords.magnitudeLE y).length ≤ k := by
    induction k generalizing y with
    | zero =>
      rw [magnitude.empty.mpr (show y = 0 by simp at small; omega)]
      exact Nat.le_refl _
    | succ k ih =>
      rw [ReleaseWords.magnitudeLE.eq_def]
      split
      · exact Nat.zero_le _
      rw [List.length_cons]
      exact Nat.succ_le_succ (ih _ (by rw [Nat.pow_succ] at small; omega))
  have small := fits 8 _ x.toNat_lt
  obtain ⟨t, f, cur, first⟩ := code.startDigits image hit active value nz small
  have nonempty : (ReleaseWords.magnitudeLE x.toNat).length ≠ 0 :=
    fun h => nz (magnitude.empty.mp (List.length_eq_zero_iff.mp h))
  obtain ⟨g, u, z, live, size, same, data, endPC⟩ :=
    code.order image (by rw [if_neg nonempty]; exact first) cur rfl
  rw [show firstByte v (w 12) 0 = base v+560 by simp [firstByte]] at same data
  rw [Nat.zero_add] at size
  exact ⟨g, u, z, live, size.trans (ordered.length _ _).symm,
    fun i away => same i (by omega), data, endPC⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
