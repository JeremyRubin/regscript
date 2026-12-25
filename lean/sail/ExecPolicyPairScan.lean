import ExecPolicyPairScanCode

/-! A shared induction on the unread suffix checks all four Boolean
  loops. A nonzero byte ends the scan immediately. A zero byte
  reaches the limit test before the next load. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {loop onZero onOne fuel p pc policy : Nat}
  {test : Test} {bs : Bytes} {b : UInt8}

private theorem loadFields (test : Test) (w : Registers) (b : Nat) :
    let t := test.load rv w b
    Preserved w t ∧ t 10 = w 10 ∧ t 11 = w 11 ∧ t 14 = w 14 ∧
    t test.size = w test.size ∧ t test.index = rv.plus (w test.index) 1 := by
  cases test <;> refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩ <;> unfold Test.load
  all_goals
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl

private theorem oneFields (test : Test) (w : Registers) :
    let t := test.one rv w
    Preserved w t ∧ t 10 = w 10 ∧ t 11 = w 11 ∧ (test ≠ .andLeft → t 12 = 1) := by
  cases test with
  | andLeft => exact ⟨.refl _, rfl, rfl, fun ne => (ne rfl).elim⟩
  | _ => exact ⟨.put_reg _ _ _ rfl, rfl, rfl, fun _ => rfl⟩

private theorem ScanCode.read (code : ScanCode (loadLinked text 0) test loop onZero onOne)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (loop+1) w m)
    (value : SourceOp.Borrow domain m p (b::bs)) (cursor : w 14+w test.index = p) :
    Link.AtPC text domain s (fuel+4) (if b.toNat = 0 then loop else loop+5)
      (test.load rv w b.toNat) m := by
  have room := value.room
  rw [List.length_cons] at room
  apply hit.then_segment image (by decide)
  rw [code.byte, show rv.plus (w 14) (w test.index) = p from
    (Nat.mod_eq_of_lt (by omega)).trans cursor, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi =>
    value.mapped k lo (by rw [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem truth_zero (eq : b = 0) (rest : Bytes) :
    ReleaseWords.truth (b::rest) = ReleaseWords.truth rest := by rw [eq]; rfl

private theorem truth_nonzero (ne : b ≠ 0) (rest : Bytes) :
    ReleaseWords.truth (b::rest) = true := by
  simp [ReleaseWords.truth, beq_eq_false_iff_ne.mpr ne]

theorem ScanCode.scan (code : ScanCode (loadLinked text 0) test loop onZero onOne)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (loop+1) w m)
    (value : SourceOp.Borrow domain m p (b::bs))
    (cursor : w 14+w test.index = p) (limit : w test.size = w test.index+(b::bs).length)
    (packed : w 11 ≠ 0) :
    ∃ n t, Preserved w t ∧ t 10 = w 10 ∧ t 11 = w 11 ∧
      (ReleaseWords.truth (b::bs) → test ≠ .andLeft → t 12 = 1) ∧
      Link.AtPC text domain s n (if ReleaseWords.truth (b::bs) then onOne else onZero) t m := by
  induction bs generalizing w p fuel b with
  | _ =>
    have step := code.read image hit value cursor
    let r := test.load rv w b.toNat
    obtain ⟨held, len, pool, ptr, size, index⟩ := loadFields test w b.toNat
    change r 11 = _ at pool
    change r 14 = _ at ptr
    change r test.size = _ at size
    have room := value.room
    rw [List.length_cons] at room limit
    have next : r test.index = w test.index+1 := index.trans (Nat.mod_eq_of_lt (by omega))
    by_cases empty : b.toNat = 0
    · rw [if_pos empty] at step
      have edge := code.limit r
      have eq : b = 0 := UInt8.toNat_inj.mp empty
      rw [truth_zero eq]
      first
      | rw [if_pos (size.trans (limit.trans next.symm))] at edge
        exact ⟨_, r, held, len, pool, by simp [ReleaseWords.truth], step.then_tail image (by decide) edge⟩
      | rename_i c cs ih
        have stop : r test.size ≠ r test.index := by rw [size, next]; simp at limit; omega
        rw [if_neg stop] at edge
        obtain ⟨n, t, same, length, saved, out, back⟩ :=
          ih (step.then_tail image (by decide) edge) value.tail
            (by rw [ptr, next]; omega) (by rw [size, next]; omega)
            (by rw [pool]; exact packed)
        exact ⟨n, t, held.trans same, length.trans len, saved.trans pool, out, back⟩
    rw [if_neg empty] at step
    have finish := code.packed rv r
    rw [if_pos (show r 11 ≠ 0 by rw [pool]; exact packed)] at finish
    have ne : b ≠ 0 := fun eq => empty (by rw [eq]; rfl)
    rw [truth_nonzero ne, if_pos rfl]
    obtain ⟨same, length, saved, out⟩ := oneFields test r
    exact ⟨_, _, held.trans same, length.trans len, saved.trans pool, fun _ => out,
      step.then_tail image (by cases test <;> decide) finish⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
