import ExecPolicyPackWordCount

/-! The two byte orders use the same register updates. Only the
  choice of destination index differs. The biased counter ends at
  minus two, with register a5 wrapping on the last iteration. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy helper fuel p n j k : Nat} {work : Work} {xs out : Bytes}
  {x : UInt64} {format : UInt8}

variable {f : Nat}

private theorem Emitting.index (cur : Emitting domain v w pc m f n j k) (i : Nat) :
    Emitting domain v (put w 6 i) pc m f n j k :=
  ⟨cur.toActive.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl), cur.stop, cur.unit,
    cur.dst, cur.format, cur.value, cur.size, cur.remaining, cur.low, cur.high, cur.bound⟩

private theorem WordCode.choose (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+939) w m)
    (cur : Emitting domain v w pc m f n j (k+1)) :
    ∃ t fuel', Emitting domain v t pc m f n j (k+1) ∧ t 6 = (if f = 1 then j else k) ∧
      Link.AtPC text domain s fuel' (policy+932) t m := by
  have := cur.bound
  have step := code.index rv w
  dsimp only at step
  rw [cur.unit, cur.format, cur.low, show rv.plus j 0 = j from Nat.mod_eq_of_lt (by omega)] at step
  split
  · rw [if_pos (by assumption)] at step
    exact ⟨_, _, cur.index _, rfl, hit.then_tail image (by decide) step⟩
  rw [if_neg (by assumption)] at step
  have held := cur.index j
  have reverse := code.reverse rv (put w 6 j)
  have last : put w 6 j 15 = k := by rw [held.high]; unfold biased; omega
  rw [last, show rv.plus k 0 = k from Nat.mod_eq_of_lt (by omega)] at reverse
  exact ⟨_, _, held.index _, rfl,
    (hit.then_tail image (by decide) step).then_tail image (by decide) reverse⟩

private theorem emitWord.fields (op : Alu) (w : Registers) :
    let t := emitWord op w
    Preserved w t ∧ t 5 = w 5 ∧ t 16 = w 16 ∧ t 17 = w 17 ∧ t 12 = w 12 ∧ t 13 = w 13 ∧
      t 10 = op.plus (w 10) (2^64-1) ∧ t 15 = op.plus (w 15) (2^64-1) ∧
      t 14 = op.plus (w 14) 1 ∧ t 11 = op.right (w 11) 8 ∧ t 6 = op.plus (w 17) (w 6) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold emitWord
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem WordCode.digit (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+939) w m)
    (cur : Emitting domain v w pc m f n j (k+1)) :
    let z := storeLE m 1 (base v+560+(if f = 1 then j else k)) n.toUInt8.toNat
    ∃ t fuel', Emitting domain v t pc z f (n/256) (j+1) k ∧
      Link.AtPC text domain s fuel' (if k = 0 then policy+1135 else policy+939) t z := by
  intro z
  obtain ⟨u, fnext, held, index, step⟩ := code.choose image hit cur
  have := held.stack.top
  have := held.stack.fits 2
  have := held.bound
  have bound : (if f = 1 then j else k) < 8 := by split <;> omega
  obtain ⟨same, r5, r16, r17, r12, r13, r10, r15, r14, r11, r6⟩ := emitWord.fields rv u
  have count : emitWord rv u 10 = biased k := by
    rw [r10, held.remaining]
    simp only [rv, add, biased]
    omega
  have high : emitWord rv u 15 = biased (k+1) := by
    rw [r15, held.high]
    simp only [rv, add, biased]
    omega
  have low : emitWord rv u 14 = j+1 := by
    rw [r14, held.low]
    exact Nat.mod_eq_of_lt (by omega)
  have word : emitWord rv u 11 = n/256 := by
    rw [r11, held.value]
    exact Nat.shiftRight_eq_div_pow _ _
  have dst : rv.plus (emitWord rv u 6) 0 = base v+560+(if f = 1 then j else k) := by
    rw [r6, held.dst, index]
    simp only [rv, add]
    omega
  refine ⟨_, fnext+7, ⟨held.toActive.keep same (fun i lo hi => store_outside _ _ _ _ _ (by omega)),
    r5.trans held.stop, r16.trans held.unit, r17.trans held.dst, r12.trans held.format,
    word, r13.trans (held.size.trans (by omega)), count,
    low, high, by omega⟩, ?_⟩
  apply step.then_segment image (by decide)
  rw [code.emit]
  dsimp only
  rw [dst, held.value]
  refine Link.Reaches.store (show rv.byte n = n.toUInt8.toNat from rfl) ?_
  rw [count, held.stop]
  unfold biased
  by_cases last : k = 0
  · rw [if_pos (by omega), if_pos last]
    exact .tail _ _ _ _
  rw [if_neg (by omega), if_neg last]
  exact .tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
