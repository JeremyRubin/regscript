import ExecPolicyLoad32Take
import ExecPolicyLoad32Debit
import ExecPolicyLoad32Fold

/-! On a short witness the debit remains charged. Only a successful take advances the cursor. -/
namespace RegScript.RV64.SailProof.PolicyOp.Load32

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {pc policy take fuel p pos left : Nat} {work : Work} {stream : List UInt8}

private theorem borrowedPrefix (payload : SourceOp.Borrow domain m (p+pos) stream)
    (away : ∀ i, p+pos ≤ i → i < p+pos+stream.length →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i))
    (top : base v+624 = v 2) :
    SourceOp.Borrow domain (after v (receipt v m work) p pos stream.length)
      (p+pos) (stream.take 4) := by
  have taken : SourceOp.Borrow domain m (p+pos) (stream.take 4) := by
    have := payload.room
    refine ⟨by rw [List.length_take]; omega,
      fun i lo hi => payload.mapped i lo (by rw [List.length_take] at hi; omega), ?_⟩
    intro i b found
    have := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_take] at this
    rw [List.getElem?_take, if_pos (by omega)] at found
    exact payload.bytes _ _ found
  apply taken.keep
  intro i lo hi
  rw [List.length_take] at hi
  obtain ⟨stack, machine⟩ := away i lo (by omega)
  exact (outside i (by omega) (by omega)).trans (receipt_outside _ _ _ _ (by omega))

theorem Code.run (code : Code (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (policy+42) w m)
    (active : Active domain v w pc m) (machine : VerifyMachine domain v m work)
    (pointer : readLE m 8 (v 10+40) = p)
    (length : readLE m 8 (v 10+48) = pos+stream.length) (idx : readLE m 8 (v 10+56) = pos)
    (nonnull : stream ≠ [] → p ≠ 0) (payload : SourceOp.Borrow domain m (p+pos) stream)
    (away : ∀ i, p+pos ≤ i → i < p+pos+stream.length →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i)) :
    if work.remaining.toNat = 0 then Answer text domain s v pc m false
    else
      let z := receipt v m (bodyCost work 1)
      if stream.length < 4 then Answer text domain s v pc z false
      else
        let a := after v z p pos stream.length
        ∃ n t, Active domain v t pc a ∧ t 10 = VM.unsigned (stream.take 4).reverse ∧
          Link.AtPC text domain s n (policy+679) t a := by
  have charge := code.charge layout leaf.toImage hit active machine
  split
  · rename_i zero
    rwa [if_pos zero] at charge
  rename_i funded
  rw [if_neg funded] at charge
  obtain ⟨_, live, next⟩ := charge
  let z := receipt v m (bodyCost work 1)
  have same (i : Nat) (gap : v 10+24 ≤ i) : z i = m i := receipt_outside _ _ _ _ (.inr gap)
  have checked := code.checked layout leaf next live machine.mapped machine.room machine.above
    ((read_same _ _ (fun i lo _ => same i (by omega))).trans pointer)
    ((read_same _ _ (fun i lo _ => same i (by omega))).trans length)
    ((read_same _ _ (fun i lo _ => same i (by omega))).trans idx)
  dsimp only
  split
  · rename_i short
    rwa [if_pos short] at checked
  rename_i enough
  rw [if_neg enough] at checked
  obtain ⟨_, _, held, back⟩ := checked
  have := active.stack.top
  have := machine.above
  have valid : pos+stream.length < 2^64 := length ▸ read_fits m 8 _
  have fields := Take.span (rd := v 10+40) (dst := base v+16) z p valid
    (show 4 ≤ stream.length by omega) (by omega) (Or.inl (by omega))
  have positive : p ≠ 0 := nonnull (by intro eq; rw [eq, List.length_nil] at enough; omega)
  have := payload.room
  rw [RVReader.borrowed, if_neg positive, Nat.mod_eq_of_lt (by omega)] at fields
  exact code.decode leaf.toImage back held (by omega) fields.1 fields.2
    (borrowedPrefix payload away active.stack.top) (by rw [List.length_take]; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Load32
