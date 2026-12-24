import WalkExecFlow

/-! A successful path leaves a bounded register file for its
  continuation. Each checked range can therefore be reused with
  the file left by an enclosing branch or the previous loop visit. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId ReleaseBatch

variable {width depth : Nat} {banks : List ReleaseMachine.Bank} {ids : List Nat}
  {file : Register → Bytes} {bs : Bytes} {op arg sel : UInt8}

def FlowBound : Option FlowResult → Prop
  | none => True
  | some result => ∀ r, (result.file r).length ≤ 520

theorem FlowBound.charge {out : Option FlowResult} {cost ticks : Nat} (ok : FlowBound out) :
    FlowBound (flowCharge cost ticks out) := by
  cases out <;> exact ok

def FlowTotal (width : Nat) (banks : List ReleaseMachine.Bank)
    (ids : List Nat) (depth : Nat) (bs : Bytes) : Prop :=
  ∀ file : Register → Bytes, (∀ r, (file r).length ≤ 520) →
    ∃ out, Flow width banks ids depth file bs out ∧ FlowBound out

theorem FlowTotal.nil : FlowTotal width banks ids depth [] :=
  fun _ bounded => ⟨_, .metered .nil, bounded⟩

theorem FlowTotal.pair (kind : IsReserved op) (tail : FlowTotal width banks ids depth bs) :
    FlowTotal width banks ids depth (op::arg::bs) := by
  intro file bounded
  obtain ⟨_, run, ok⟩ := tail file bounded
  exact ⟨_, .pair kind run, ok.charge⟩

theorem FlowTotal.verify (tail : FlowTotal width banks ids depth bs) :
    FlowTotal width banks ids depth (0x52::sel::bs) := by
  intro file bounded
  cases tested : (Tests.sources file banks).verify sel ids.head? with
  | none => exact ⟨none, .rejected (.verifyFailed tested), trivial⟩
  | some fee =>
    obtain ⟨_, run, ok⟩ := tail file bounded
    exact ⟨_, .verify tested run, ok.charge⟩

/-- Bank reads may need an external payload. The remaining selectors
    either fail or resolve to a known resident source. -/
def localSelector (width : Nat) (sel : UInt8) : Prop :=
  ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128) ∧
    (32 ≤ sel.toNat ∧ sel.toNat < 48 → RestrictedC.zeroLength sel.toNat ≤ width)

instance (width : Nat) (sel : UInt8) : Decidable (localSelector width sel) := by
  unfold localSelector
  infer_instance

theorem FlowTotal.copy (family : op.toNat / 16 = 11) (dst : op.toNat % 16 < 15)
    (src : localSelector width sel) (tail : FlowTotal width banks ids depth bs) :
    FlowTotal width banks ids depth (op::0x15::sel::bs) := by
  intro file bounded
  cases read : SourceOp.value file banks ids.head? sel with
  | none => exact ⟨none, .missing family dst read, trivial⟩
  | some xs =>
    have value : AssignValue width file ids.head? sel xs := by
      unfold SourceOp.value at read
      split at read
      · rename_i reg
        have eq := Option.some.inj read
        exact .register reg eq (by rw [← eq]; exact bounded _)
      rw [if_neg src.1, SourceOp.immediateValue] at read
      split at read
      · rename_i h
        cases read
        exact .literal h.1 h.2
      split at read
      · rename_i h
        cases read
        exact .zero h.1 h.2 (src.2 h)
      split at read
      · rename_i h
        obtain ⟨i, active, rfl⟩ := Option.map_eq_some_iff.mp read
        exact .ordinal h active
      contradiction
    have next : ∀ r, (copyFile file op xs r).length ≤ 520 := by
      intro r
      unfold copyFile
      split
      · exact (value.release banks).2
      exact bounded r
    obtain ⟨_, run, ok⟩ := tail _ next
    exact ⟨_, .copy family dst value run, ok.charge⟩

theorem FlowTotal.branch {x : BranchPrefix} (room : depth < 32) (read : x.Read bs)
    (arms : ∀ yes, FlowTotal width banks ids (depth+1) (x.arm yes))
    (tail : FlowTotal width banks ids depth x.tail) :
    FlowTotal width banks ids depth (0x53::sel::bs) := by
  intro file bounded
  cases tested : (Tests.sources file banks).branch sel ids.head? with
  | none => exact ⟨none, .rejected (.invalid room read tested), trivial⟩
  | some yes =>
    obtain ⟨_|⟨next, cost, ticks⟩, arm, ready⟩ := arms yes file bounded
    · exact ⟨none, .branchStopped room read tested arm, trivial⟩
    obtain ⟨_, run, ok⟩ := tail next ready
    exact ⟨_, .branch room read tested arm run, ok.charge⟩

theorem FlowTotal.loop {x : Prefix} (room : ids.length < 4) (parsed : readLoop bs = some x)
    (body : ∀ i, FlowTotal width banks (i::ids) depth (x.rest.take x.width.toNat))
    (tail : FlowTotal width banks ids depth (x.rest.drop x.width.toNat)) :
    FlowTotal width banks ids depth (0x50::bs) := by
  intro file bounded
  by_cases empty : x.width.toNat = 0
  · exact ⟨none, .rejected (.emptyLoop parsed empty), trivial⟩
  have visits (n : Nat) (bound : n ≤ x.last.toNat+1) :
      Flow width banks ids depth file (0x50::bs) none ∨
      ∃ (files : Nat → Register → Bytes) (fees ticks : Nat → Nat),
        files 0 = file ∧ (∀ r, (files n r).length ≤ 520) ∧
        ∀ i, i < n → Flow width banks (i::ids) depth (files i) (x.rest.take x.width.toNat)
          (some ⟨files (i+1), fees i, ticks i⟩) := by
    induction n with
    | zero =>
      exact .inr ⟨fun _ => file, fun _ => 0, fun _ => 0, rfl, bounded, fun i lt => by omega⟩
    | succ n ih =>
      rcases ih (by omega) with bad | ⟨files, fees, ticks, first, ready, earlier⟩
      · exact .inl bad
      obtain ⟨_|⟨next, cost, count⟩, step, ok⟩ := body n (files n) ready
      · left
        rw [← first]
        exact .loopStopped room parsed empty (show n ≤ x.last.toNat by omega) earlier step
      right
      refine ⟨fun i => if i = n+1 then next else files i,
        fun i => if i = n then cost else fees i, fun i => if i = n then count else ticks i,
        by simpa using first, by simpa [FlowBound] using ok, ?_⟩
      intro i lt
      by_cases last : i = n
      · subst i
        simpa using step
      simpa only [if_neg last, if_neg (show i ≠ n+1 by omega),
        if_neg (show i+1 ≠ n+1 by omega)] using earlier i (by omega)
  rcases visits _ (Nat.le_refl _) with bad | ⟨files, fees, ticks, first, ready, visits⟩
  · exact ⟨none, bad, trivial⟩
  obtain ⟨_, run, ok⟩ := tail _ ready
  rw [← first]
  exact ⟨_, .loop room parsed empty (fun i le => visits i (Nat.lt_succ_of_le le)) run, ok.charge⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
