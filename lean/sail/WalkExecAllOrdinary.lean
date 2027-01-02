import WalkExecAllOrdinaryFields
import RegScript.ReleasePartitions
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

private theorem baseFields (route : handler b = 167)
    (read : frame dir defn loops b (args ++ rest) = some (.ordinary (.op args rest))) :
    BaseOperands b args rest := by
  obtain ⟨allowed, live⟩ := (baseRoute b).mp route
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  obtain ⟨_, c, d, e, br⟩ := no_control (b := b) (by omega)
  by_cases shared : sharedFamily (b.toNat / 16)
  · apply BaseOperands.shared shared
    rw [← shared_physical dir defn loops shared, ReleaseRange.physical, read]
    rfl
  have other : b.toNat / 16 = 3 ∨ b.toNat / 16 = 9 ∨
      b.toNat / 16 = 10 ∨ b.toNat / 16 = 12 := by unfold sharedFamily at shared; omega
  rcases other with h|h|h|h <;>
    simp [frame, c, d, e, br, h, Option.bind_eq_some_iff] at read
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

private theorem effectFields (family : b.toNat / 16 = 5) (normal : ¬extended b)
    (plain : Extensions.opcode b (args ++ rest) = none)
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
    ⟨family, loop, branch, normal, not_or.mpr ⟨direct, not_or.mpr ⟨batch, restore⟩⟩⟩
  have parsed : ReleaseEffectFields.control b (args ++ rest) = some (.op args rest) := by
    rw [← Effect.physical dir defn loops ok,
      ReleaseRange.physical, Extensions.reader, plain]
    simp only [Extensions.Alu.scan_other (h := b) (by omega)]
    change (ReleaseRange.physical frame dir defn loops b (args ++ rest)) = _
    rw [ReleaseRange.physical, read]
    rfl
  unfold ReleaseEffectFields.control at parsed
  split at parsed
  · cases parsed
  rename_i kind assigned
  exact .effect (effectRoute ok) ok assigned parsed

private theorem fallback (plain : Extensions.opcode b (args ++ rest) = none)
    (nonAlu : b.toNat / 16 ≠ 8)
    (read : frame dir defn loops b (args ++ rest) = some (.ordinary (.op args rest))) :
    OrdinaryRoute b args rest := by
  have empty : Extensions.opcode b [] = none := by
    unfold Extensions.opcode at plain ⊢
    split
    · rename_i op eq
      rw [eq] at plain
      contradiction
    simp
  have normal : ¬extended b :=
    (show ∀ j : Fin 256, let h := UInt8.ofFin j
       Extensions.opcode h [] = none → ¬extended h by decide +kernel) b.toFin empty
  by_cases effect : b.toNat / 16 = 5
  · exact effectFields effect normal plain read
  by_cases policy : b.toNat / 16 = 11
  · exact policyFields policy read
  obtain ⟨repeat_, c, d, e, br⟩ := no_control effect
  by_cases constant : b.toNat / 16 = 2
  · have route : handler b = 87 := by
      rw [handler, if_neg repeat_, if_neg normal, constant]
      rfl
    simp [frame, c, d, e, br, constant, Option.bind_eq_some_iff] at read
    rcases ReleaseConstantFields.scanned read with bad | ⟨_, _, eq, _, shape⟩
    · cases bad
    cases eq
    exact .constant route constant read shape
  have unmarked : handler b ≠ 160 := fun mark =>
    by have eq := read.symm.trans (packed_frame dir defn loops _ mark); cases eq
  have route : handler b = 167 := by
    rw [handler, if_neg repeat_, if_neg normal] at unmarked ⊢
    split <;> first | rfl | contradiction | skip
    all_goals
      rename_i eq
      rw [eq] at unmarked
      exact False.elim (unmarked rfl)
  exact .base route (baseFields route read)

/-- CHAIN has new selectors but still calls rs_base_op. The other
  extension opcodes enter rs_extension or rs_initial_state. -/
private theorem chainHeader (selected : Extensions.opcode b tail = some .chain) :
    b.toNat / 16 = 14 ∧ handler b = 167 := by
  have direct : Extensions.opcode b [] = some .chain := by
    unfold Extensions.opcode at selected ⊢
    split at selected
    · exact selected
    repeat' first | split at selected | contradiction
  exact (show ∀ i : Fin 256, let h := UInt8.ofFin i
    Extensions.opcode h [] = some .chain → h.toNat / 16 = 14 ∧ handler h = 167 by
    decide +kernel) b.toFin direct

theorem decodeOrdinary
    (read : Extensions.reader dir defn loops b tail = some (.ordinary (.op args rest))) :
    tail = args ++ rest ∧ OrdinaryRoute b args rest := by
  have split : tail = args ++ rest := Extensions.reader_parts _ _ _ _ _ _ read
  refine ⟨split, ?_⟩
  subst tail
  unfold Extensions.reader at read
  cases op : Extensions.opcode b (args ++ rest) with
  | none =>
    rw [op] at read
    rcases Extensions.Alu.scan_cases read with ⟨old,nonAlu⟩ | bad | ⟨x,y,more,_,same,family,slot⟩
    · exact fallback op nonAlu old
    · cases bad
    · cases same
      exact .alu family slot
  | some code =>
    rw [op] at read
    obtain ⟨_, fields, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    by_cases chain : code = .chain
    · subst code
      obtain ⟨family, route⟩ := chainHeader op
      refine .base route (.shared (by rw [family]; unfold sharedFamily; decide) ?_)
      simpa [Wire.frame, family, Extensions.Opcode.frame] using fields
    exact .extension op chain fields

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
