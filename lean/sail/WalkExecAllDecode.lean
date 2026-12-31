import RegScript.CSource.Physical.ActiveHeader
import WalkExecBranchSlice
import WalkLoopRead
import RegScript.ReleasePartitions

/-! Recover the executable IF and REPEAT readers from a successful
  release frame. The policy parser also knows an IF format, but its
  kind is a marker in the packed dispatcher. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseControl

variable {dir : ReleaseControl.Directory} {defn : Option Nat} {loops n : Nat} {b cond last : UInt8}
  {tail yes no body rest : Bytes} {f : Wire.Frame}

private def nested : Wire.Frame → Prop
  | .branch .. | .loop .. => True
  | _ => False

private theorem notFixed (child : nested f) (hit : Wire.fixed n tail = some f) : False := by
  rw [Wire.CPolicyFrame.fixed_prefix] at hit
  split at hit <;> cases hit
  exact child

private theorem notVector (child : nested f) (hit : Wire.vector n tail = some f) : False := by
  unfold Wire.vector at hit
  split at hit
  · exact notFixed child hit
  contradiction

private theorem notEffect (child : nested f) (hit : ReleaseEffectFields.control b tail = some f) :
    False := by
  unfold ReleaseEffectFields.control at hit
  split at hit
  · cases hit; exact child
  unfold ReleaseEffectFields.frame at hit
  split at hit
  · exact notFixed child hit
  split at hit
  · split at hit
    · exact notFixed child hit
    simp only [bind, Option.bind_eq_some_iff] at hit
    obtain ⟨⟨_,_⟩,_,out⟩ := hit
    split at out
    · cases out; exact child
    exact notFixed child out
  contradiction

private theorem notPolicy {k : UInt8} (child : nested f) (allowed : ¬policyMarker k.toNat = true)
    (hit : policy b k tail = some f) : False := by
  have other : k.toNat ≠ 0x14 := by intro h; rw [h] at allowed; exact allowed rfl
  unfold policy at hit
  split at hit
  · obtain ⟨_,_,_,rfl,_⟩ := ReleaseSliceFields.operands hit
    exact child
  split at hit
  · exact notFixed child hit
  split at hit
  · exact notFixed child hit
  simp only [Wire.policyFrame] at hit
  split at hit
  · cases hit; exact child
  split at hit
  · cases hit; exact child
  split at hit <;> first | exact notFixed child hit | contradiction | skip
  · obtain ⟨⟨_,_⟩,_,out⟩ := Option.bind_eq_some_iff.mp hit
    exact notFixed child out
  split at hit
  · split at hit
    · exact notFixed child hit
    simp only [bind, Option.bind_eq_some_iff] at hit
    obtain ⟨⟨_,_⟩,_,out⟩ := hit
    split at out
    · cases out; exact child
    exact notFixed child out
  contradiction

private theorem controlHeader (read : ReleaseControl.frame dir defn loops b tail = some (.ordinary f))
    (child : nested f) :
    b = 0x53 ∨ b = 0x50 := by
  unfold frame at read
  by_cases call : b = 0x5c ∨ b = 0x5e <;> simp only [call, if_true, if_false] at read
  · rcases direct_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
    exact False.elim child
  by_cases batch : b = 0x5d <;> simp only [batch, if_true, if_false] at read
  · rcases batch_shape read with bad | ⟨_,_,bad,_⟩ <;> cases bad
    exact False.elim child
  by_cases cond : b = 0x53 <;> simp only [cond, if_true, if_false] at read
  · exact .inl cond
  by_cases hash : b.toNat / 16 = 1 <;> simp only [hash, if_true, if_false] at read
  · simp only [ReleaseHashFields.frame, bind, Option.bind_assoc] at read
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,fixed,eq⟩ := Option.bind_eq_some_iff.mp out
    cases eq
    exact False.elim (notFixed child fixed)
  by_cases const : b.toNat / 16 = 2 <;> simp only [const, if_true, if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseConstantFields.scanned read with rfl | ⟨_,_,rfl,_⟩ <;> exact False.elim child
  by_cases digits : b.toNat / 16 = 9 <;> simp only [digits, if_true, if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    exact False.elim (notFixed child read)
  by_cases reduction : b.toNat / 16 = 10 <;> simp only [reduction, if_true, if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseReductionFields.scanned read with rfl | ⟨_,_,rfl,_⟩ <;> exact False.elim child
  by_cases equal : b.toNat / 16 = 12 <;> simp only [equal, if_true, if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    rcases ReleaseEqualFields.scanned read with rfl | ⟨_,_,rfl,_⟩ <;> exact False.elim child
  by_cases slice : b.toNat / 16 = 3 <;> simp only [slice, if_true, if_false] at read
  · simp [Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,rfl,_⟩ := ReleaseSliceFields.operands read
    exact False.elim child
  split at read
  · simp [Option.bind_eq_some_iff] at read
    exact False.elim (notEffect child read)
  rename_i effect
  by_cases loop : b.toNat / 16 = 5
  · exact .inr (Decidable.byContradiction fun ne => effect ⟨loop, ne⟩)
  split at read
  · rename_i base
    have other : b.toNat / 16 ≠ 11 := by simpa using base
    have : b.toNat / 16 = 0 ∨ b.toNat / 16 = 4 ∨ b.toNat / 16 = 6 ∨
        b.toNat / 16 = 7 ∨ b.toNat / 16 = 8 ∨ b.toNat / 16 = 13 ∨ b.toNat / 16 = 14 ∨
        b.toNat / 16 = 15 := by have := b.toNat_lt; omega
    simp [Option.bind_eq_some_iff] at read
    exfalso
    rcases this with h|h|h|h|h|h|h|h <;> simp only [Wire.frame, h] at read <;>
      first | exact notFixed child read | exact notVector child read | (cases read; exact child)
  cases tail with
  | nil => contradiction
  | cons k args =>
    dsimp only at read
    split at read
    · cases read; exact False.elim child
    rename_i allowed
    split at read
    · exact False.elim (bankFrame_ne_ordinary _ _ _ _ read)
    simp [Option.bind_eq_some_iff] at read
    exact False.elim (notPolicy child allowed read)

theorem decodeBranch
    (read : Extensions.reader dir defn loops b tail = some (.ordinary (.branch cond n yes no rest))) :
    b = 0x53 ∧ ∃ bs, ∃ x : BranchPrefix, tail = cond::bs ∧ x.Read bs ∧
      n = 1+1+Wire.compactWidth x.left+Wire.compactWidth x.right ∧
      yes = x.arm true ∧ no = x.arm false ∧ rest = x.tail := by
  rcases CSource.Physical.ActiveWalk.frameShape read with read | bad | ⟨_, _, bad⟩
  all_goals try cases bad
  rcases controlHeader read trivial with rfl | rfl
  · cases tail with
    | nil => contradiction
    | cons sel bs =>
      simp [frame, ReleaseControl.branch, Option.bind_eq_some_iff] at read
      obtain ⟨left, mid, lhs, right, bytes, rhs, _, _, first, _, _, second,
        rfl, rfl, rfl, rfl, rfl⟩ := read
      simp [Wire.span] at first second
      obtain ⟨_, rfl, rfl⟩ := first
      obtain ⟨upper, rfl, rfl⟩ := second
      rw [List.length_drop] at upper
      refine ⟨rfl, bs, ⟨left, right, bytes⟩, rfl, ⟨⟨mid, lhs, rhs⟩, ?_⟩, rfl, rfl, rfl, rfl⟩
      dsimp only
      omega
  rw [readLoop_release] at read
  cases h : readLoop tail <;> rw [h] at read <;> cases read

theorem decodeLoop
    (read : Extensions.reader dir defn loops b tail = some (.ordinary (.loop last body rest))) :
    b = 0x50 ∧ ∃ x, readLoop tail = some x ∧ last = x.last ∧
      body = x.rest.take x.width.toNat ∧ rest = x.rest.drop x.width.toNat := by
  rcases CSource.Physical.ActiveWalk.frameShape read with read | bad | ⟨_, _, bad⟩
  all_goals try cases bad
  rcases controlHeader read trivial with rfl | rfl
  · cases tail <;> simp [frame, ReleaseControl.branch, Option.bind_eq_some_iff] at read
  rw [readLoop_release] at read
  cases eq : readLoop tail with
  | none => rw [eq] at read; contradiction
  | some x =>
    rw [eq] at read
    cases read
    exact ⟨rfl, x, rfl, rfl, rfl, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
