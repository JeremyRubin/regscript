import WalkExecAllOrdinaryFields
import WalkExecBaseCall
import WalkExecEffectGuard
import WalkExecSpecialReplay
import WalkLoopRead

/-! Recover a concrete dispatch route for every successful ordinary
  frame, independently of the definition, loop depth and live CPU. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseControl

variable {dir : ReleaseControl.Directory} {defn : Option Nat} {loops : Nat}
  {b : UInt8} {args rest tail : Bytes}

private theorem baseFields (route : handler b = 145)
    (read : frame dir defn loops b (args ++ rest) = some (.ordinary (.op args rest))) :
    BaseOperands b args rest := by
  obtain ⟨allowed, live⟩ := (baseRoute b).mp route
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  obtain ⟨_, c, d, e, br⟩ := no_control (b := b) (by omega)
  by_cases shared : sharedFamily (b.toNat / 16)
  · apply BaseOperands.shared shared
    rw [← shared_physical dir defn loops shared, ReleaseRange.physical, read]
    rfl
  have other : b.toNat / 16 = 1 ∨ b.toNat / 16 = 3 ∨ b.toNat / 16 = 9 ∨
      b.toNat / 16 = 10 ∨ b.toNat / 16 = 12 := by unfold sharedFamily at shared; omega
  rcases other with h|h|h|h|h <;>
    simp [frame, c, d, e, br, h, Option.bind_eq_some_iff] at read
  · exact .hash h read
  · exact .slice h read
  · exact .digits h (fixedWidth read)
  · exact .reduction h read
  exact .equal h live read

private theorem policyFields (family : b.toNat / 16 = 11)
    (read : frame dir defn loops b (args ++ rest) = some (.ordinary (.op args rest))) :
    OrdinaryRoute b args rest := by
  obtain ⟨_, c, d, e, br⟩ := no_control (b := b) (by omega)
  generalize split : args ++ rest = tail at read
  cases tail with
  | nil => simp [frame, c, d, e, br, family] at read
  | cons kind tail =>
    by_cases marker : policyMarker kind.toNat = true
    · simp [frame, c, d, e, br, family, marker] at read
    have live : policyMarker kind.toNat = false := Bool.eq_false_iff.mpr marker
    by_cases bank : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166
    · simp [frame, c, d, e, br, family, live, bank] at read
      exact False.elim (bankFrame_ne_ordinary _ _ _ _ read)
    simp [frame, c, d, e, br, family, live, bank, Option.bind_eq_some_iff] at read
    exact OrdinaryRoute.ofPolicy family live bank read split.symm

private theorem effectFields (family : b.toNat / 16 = 5)
    (read : frame dir defn loops b (args ++ rest) = some (.ordinary (.op args rest))) :
    OrdinaryRoute b args rest := by
  by_cases loop : b = 0x50
  · subst b
    rw [readLoop_release] at read
    cases h : readLoop (args ++ rest) <;> rw [h] at read <;> cases read
  by_cases branch : b = 0x53
  · subst b
    generalize args ++ rest = tail at read
    cases tail <;> simp [frame, ReleaseControl.branch, Option.bind_eq_some_iff] at read
  by_cases call : b = 0x5c ∨ b = 0x5e
  · rw [frame, if_pos call] at read
    rcases direct_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  by_cases batch : b = 0x5d
  · rw [frame, if_neg call, if_pos batch] at read
    rcases batch_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
  obtain ⟨direct, restore⟩ := not_or.mp call
  have ok : Effect.handles b :=
    ⟨family, loop, branch, not_or.mpr ⟨direct, not_or.mpr ⟨batch, restore⟩⟩⟩
  have parsed : ReleaseEffectFields.control b (args ++ rest) = some (.op args rest) := by
    rw [← Effect.physical dir defn loops ok, ReleaseRange.physical, read]
    rfl
  unfold ReleaseEffectFields.control at parsed
  split at parsed
  · cases parsed
  rename_i kind assigned
  exact .effect (effectRoute ok) ok assigned parsed

theorem decodeOrdinary
    (read : frame dir defn loops b tail = some (.ordinary (.op args rest))) :
    tail = args ++ rest ∧ OrdinaryRoute b args rest := by
  have split : tail = args ++ rest := frame_parts _ _ _ _ _ _ read
  refine ⟨split, ?_⟩
  subst tail
  by_cases effect : b.toNat / 16 = 5
  · exact effectFields effect read
  by_cases policy : b.toNat / 16 = 11
  · exact policyFields policy read
  obtain ⟨repeat_, c, d, e, br⟩ := no_control effect
  by_cases constant : b.toNat / 16 = 2
  · have route : handler b = 80 := by
      rw [handler, if_neg repeat_, if_neg (no_cf (by omega)), constant]
      rfl
    simp [frame, c, d, e, br, constant, Option.bind_eq_some_iff] at read
    rcases ReleaseConstantFields.scanned read with bad | ⟨_, _, eq, _, shape⟩
    · cases bad
    cases eq
    exact .constant route constant read shape
  have unmarked : handler b ≠ 440 := fun mark =>
    by have eq := read.symm.trans (packed_frame dir defn loops _ mark); cases eq
  have route : handler b = 145 := by
    have other : b ≠ 0xcf := by rintro rfl; exact unmarked rfl
    rw [handler, if_neg repeat_, if_neg other] at unmarked ⊢
    split <;> first | rfl | contradiction | skip
    all_goals
      rename_i eq
      rw [eq] at unmarked
      exact False.elim (unmarked rfl)
  exact .base route (baseFields route read)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
