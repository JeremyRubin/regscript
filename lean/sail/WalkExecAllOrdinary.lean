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

private theorem baseFields (route : handler b = 215)
    (read : Extensions.reader dir defn loops b (args ++ rest) = some (.ordinary (.op args rest))) :
    BaseOperands b args rest := by
  obtain ⟨allowed, live⟩ := (baseRoute b).mp route
  have phys : ReleaseRange.physical Extensions.reader dir defn loops b (args ++ rest) =
      some (.op args rest) := by rw [ReleaseRange.physical, read]; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  by_cases slice : b.toNat / 16 = 3
  · rw [Slice.physical dir defn loops slice] at phys
    exact .slice slice phys
  by_cases path : b.toNat / 16 = 7
  · rw [pathPhysical dir defn loops path] at phys
    exact .path path (fixedWidth phys)
  by_cases chain : b.toNat / 16 = 14
  · rw [chainPhysical dir defn loops chain] at phys
    exact .chain chain phys
  have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨_, c, d, e, br⟩ := no_control (b := b) (by omega)
  have unmap (result : Option Wire.Frame)
      (ok : result.map Frame.ordinary = some (.ordinary (.op args rest))) :
      result = some (.op args rest) := by
    cases result <;> cases ok; rfl
  rw [Extensions.reader, ordinary_opcode mem live] at read
  simp only [Extensions.Packing.scan_ordinary mem] at read
  rcases show b.toNat / 16 = 0 ∨ b.toNat / 16 = 4 ∨ b.toNat / 16 = 9 ∨
      b.toNat / 16 = 10 ∨ b.toNat / 16 = 12 by omega with h | h | h | h | h
  · apply BaseOperands.shared h
    rw [← shared_physical dir defn loops h, ReleaseRange.physical]
    have eq : frame dir defn loops b (args ++ rest) = some (.ordinary (.op args rest)) := by
      simpa [h] using read
    rw [eq]; rfl
  · apply BaseOperands.bits h
    apply fixedWidth (tail := args ++ rest) (rest := rest)
    apply unmap
    simpa [h] using read
  · apply BaseOperands.digits h
    apply fixedWidth (tail := args ++ rest) (rest := rest)
    apply unmap
    by_cases compact : 98 ≤ (args ++ rest).headD 0 ∧ (args ++ rest).headD 0 < 128 <;>
      simp only [digitsRest, compact, h, and_true, and_false, ↓reduceIte] at read ⊢ <;>
      simpa [frame, c, d, e, br, h, Option.bind_eq_some_iff] using read
  · apply BaseOperands.reduction h
    apply unmap
    by_cases compact : (args ++ rest).headD 0 ≥ 128 <;>
      simp only [reductionFrame, compact, h, and_true, and_false, ↓reduceIte] at read ⊢ <;>
      simpa [frame, c, d, e, br, h, Option.bind_eq_some_iff] using read
  apply BaseOperands.equal h live
  apply unmap
  simpa [frame, c, d, e, br, h, Option.bind_eq_some_iff] using read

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
    rw [← Effect.physical dir defn loops ok, ReleaseRange.physical, read]
    rfl
  unfold ReleaseEffectFields.control at parsed
  split at parsed
  · cases parsed
  rename_i kind assigned
  exact .effect (effectRoute ok) ok assigned parsed

private theorem unaryFields (family : b.toNat / 16 = 13)
    (plain : Extensions.opcode b (args ++ rest) = none)
    (read : Extensions.reader dir defn loops b (args ++ rest) = some (.ordinary (.op args rest))) :
    OrdinaryRoute b args rest := by
  rw [Extensions.reader, plain] at read
  simp only [Extensions.Packing.scan_unary family] at read
  split at read
  · cases read
  rename_i live
  have width : args.length =
      if 80 ≤ (args ++ rest).headD 0 ∧ (args ++ rest).headD 0 % 16 = 15 then 2 else 1 := by
    split at read <;> obtain ⟨_, fields, eq⟩ := Option.map_eq_some_iff.mp read <;>
      cases eq <;> split <;> first | contradiction | exact fixedWidth fields
  cases args with
  | nil =>
    rw [List.length_nil] at width
    split at width <;> contradiction
  | cons tag xs =>
    simp only [List.cons_append, List.headD_cons, List.length_cons] at width live
    have other : ¬(56 ≤ tag.toNat ∧ tag.toNat ≤ 62) ∧ ¬(64 ≤ tag.toNat ∧ tag.toNat ≤ 79) := by
      have empty : Extensions.opcode b [] = none := by
        unfold Extensions.opcode at plain ⊢
        split
        · rename_i op eq
          rw [eq] at plain
          contradiction
        simp
      unfold Extensions.opcode at plain empty
      split at plain
      · contradiction
      simp only [family, List.cons_append, List.head?_cons] at plain
      exact (show ∀ i : Fin 256, let x := UInt8.ofFin i
          (if 56 ≤ x ∧ x ≤ 62 then some Extensions.Opcode.initial
            else if x / 16 = 4 then some .txGet else none) = none →
          ¬(56 ≤ x.toNat ∧ x.toNat ≤ 62) ∧ ¬(64 ≤ x.toNat ∧ x.toNat ≤ 79)
        by decide +kernel) tag.toFin plain
    have openRow : tag.toNat ≠ 55 ∧ tag.toNat ≠ 63 :=
      ⟨fun eq => live (.inl (UInt8.toNat_inj.mp eq)), fun eq => live (.inr (UInt8.toNat_inj.mp eq))⟩
    simp only [show (80 : UInt8) ≤ tag ↔ 80 ≤ tag.toNat from UInt8.le_iff_toNat_le] at width
    by_cases constant : 48 ≤ tag.toNat ∧ tag.toNat ≤ 54
    · rw [if_neg (by omega)] at width
      have eq := List.length_eq_zero_iff.mp (Nat.succ.inj width)
      subst xs
      exact .constant (.special family constant)
    apply OrdinaryRoute.unary family (by omega)
    split
    · next wide => rw [if_pos wide] at width; omega
    next narrow => rw [if_neg narrow] at width; omega

/-- CHAIN has new selectors but still calls rs_base_op. The other
  extension opcodes enter rs_extension or rs_initial_state. -/
private theorem chainHeader (selected : Extensions.opcode b tail = some .chain) :
    b.toNat / 16 = 14 ∧ handler b = 215 := by
  have direct : Extensions.opcode b [] = some .chain := by
    unfold Extensions.opcode at selected ⊢
    split at selected
    · exact selected
    repeat' first | split at selected | contradiction
  exact (show ∀ i : Fin 256, let h := UInt8.ofFin i
    Extensions.opcode h [] = some .chain → h.toNat / 16 = 14 ∧ handler h = 215 by
    decide +kernel) b.toFin direct

theorem decodeOrdinary
    (read : Extensions.reader dir defn loops b tail = some (.ordinary (.op args rest))) :
    tail = args ++ rest ∧ OrdinaryRoute b args rest := by
  have split : tail = args ++ rest := Extensions.reader_parts _ _ _ _ _ _ read
  refine ⟨split, ?_⟩
  subst tail
  by_cases short : b = 0x54
  · subst b
    rw [Extensions.reader, show Extensions.opcode 0x54 (args ++ rest) = none from rfl] at read
    simp only [Extensions.Packing.scan_effect (h := 0x54) (by decide), ↓reduceIte] at read
    obtain ⟨_, fields, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    have width := fixedWidth fields
    obtain _ | ⟨x, tail⟩ := args
    · contradiction
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj width)
    exact .shortSchnorr rfl
  have original := read
  unfold Extensions.reader at read
  cases op : Extensions.opcode b (args ++ rest) with
  | none =>
    rw [op] at read
    by_cases unary : b.toNat / 16 = 13
    · exact unaryFields unary op original
    by_cases group : b.toNat / 16 = 8
    · simp only [Extensions.Packing.scan_alu group] at read
      rcases Extensions.Alu.scan_cases read with ⟨_,other⟩ | bad | ⟨x,y,more,_,same,family,slot⟩
      · contradiction
      · cases bad
      cases same
      exact .alu family slot
    by_cases policy : b.toNat / 16 = 11
    · simp only [Extensions.Packing.scan_policy policy] at read
      exact policyFields policy read
    have empty : Extensions.opcode b [] = none := by
      simpa [Extensions.opcode, unary, policy] using op
    have normal : ¬extended b :=
      (show ∀ j : Fin 256, let h := UInt8.ofFin j
        Extensions.opcode h [] = none → ¬extended h by decide +kernel) b.toFin empty
    by_cases effect : b.toNat / 16 = 5
    · simp only [Extensions.Packing.scan_effect effect, short, ↓reduceIte] at read
      exact effectFields effect normal read
    obtain ⟨repeat_, c, d, e, br⟩ := no_control (b := b) effect
    by_cases constant : b.toNat / 16 = 2
    · have route : handler b = 89 := by
        rw [handler, if_neg repeat_, if_neg normal, constant]
        rfl
      simp only [Extensions.Packing.scan_constant constant] at read
      split at read
      · cases read
      rename_i literal
      simp [frame, c, d, e, br, constant, Option.bind_eq_some_iff] at read
      rcases ReleaseConstantFields.scanned read with bad | ⟨_, _, eq, _, shape⟩
      · cases bad
      cases eq
      cases shape with
      | constant tag tail plain => exact .constant (.literal route constant plain read)
      | special id valid => exact (literal rfl).elim
    by_cases marked : b.toNat / 16 = 15
    · have route : handler b = 170 := by
        rw [handler, if_neg repeat_, if_neg normal, marked]
        rfl
      simp only [Extensions.Packing.scan_reserved marked, packed_frame dir defn loops _ route] at read
      cases read
    have route : handler b = 215 := by
      rw [handler, if_neg repeat_, if_neg normal]
      split <;> first | rfl | contradiction
    exact .base route (baseFields route original)
  | some code =>
    rw [op] at read
    obtain ⟨_, fields, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    by_cases chain : code = .chain
    · subst code
      exact .base (chainHeader op).2 (baseFields (chainHeader op).2 original)
    exact .extension op chain fields

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
