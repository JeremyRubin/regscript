import WalkScanChanges

/-! Relate exhausted scan ranges to the native grammar step.
Only the parent, resume and visit fields are read by scan. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Scan

def Scanning (v : Registers) (a : RAM) : List Native.Scan.Saved → Prop
  | [] => True
  | f::fs => Range v fs.length f.parentEnd f.resume a ∧
      readLE a 2 (v 12+12*fs.length+34) = f.loop.toNat ∧ Scanning v a fs

structure ScanState (v : Registers) (a : RAM) (state : Native.Scan.State) : Prop where
  cursor : readLE a 8 (v 12+16) = state.pc
  limit : readLE a 8 (v 12+8) = state.limit
  depth : readLE a 4 (v 12+460) = state.frames.length
  loops : readLE a 4 (v 12+464) = Native.Scan.loops state.frames
  frames : Scanning v a state.frames

variable {domain : Nat → Prop} {v : Registers} {pc p len start pos parent : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {fs : List Native.Scan.Saved}

theorem Scanning.keep (fields : Scanning v m fs)
    (same : ∀ i, v 12+24 ≤ i → i < v 12+24+12*fs.length → a i = m i) :
    Scanning v a fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    obtain ⟨range, count, lower⟩ := fields
    rw [List.length_cons, Nat.mul_succ] at same
    refine ⟨⟨(read_same _ _ ?_).trans range.size, (read_same _ _ ?_).trans range.resume⟩,
      (read_same _ _ ?_).trans count, ih lower (fun i lo hi => same i lo (by omega))⟩
    all_goals exact fun i lo hi => same i (by omega) (by omega)

theorem Scanning.pop (fields : Scanning v a fs) (small : fs.length < 36)
    (size : parent < 2^32) (resume : pos < 2^32)
    (loops : readLE a 4 (v 12+464) = Native.Scan.loops fs) :
    ScanState v (restoreRange v fs.length parent pos a) ⟨pos, parent, fs⟩ := by
  unfold restoreRange
  refine ⟨read_store _ _ _ _ (show pos < 2^64 by omega), ?_, ?_, ?_, fields.keep ?_⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show parent < 2^64 by omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show fs.length < 2^32 by omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega)]
    exact loops
  intro i lo hi
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

theorem ScanState.adjacent (h : Caller domain v pc p len) (stack : Stack domain v)
    (state : ScanState v m ⟨len, len, fs⟩) (bound : fs.length ≤ 36) (narrow : pos < 2^32) :
    ScanState v (storeLE (saved v m) 8 (v 12+8) pos) ⟨len, pos, fs⟩ := by
  have frames : Scanning v m fs := state.frames
  refine ⟨?_, read_store _ _ _ _ (show pos < 2^64 by omega), ?_, ?_, frames.keep ?_⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (stack.read h (by decide)).trans state.cursor
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (stack.read h (by decide)).trans state.depth
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (stack.read h (by decide)).trans state.loops
  intro i lo hi
  rw [store_outside _ _ _ _ _ (by omega)]
  exact stack.initial h i (by omega) (by omega)

def Advances (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc : Nat)
    (m : RAM) (state : Native.Scan.State) :=
  ∃ a, More text domain s v pc a ∧ ScanState v a state ∧ ScanChanges v a m

private theorem Continuations.scanIf (code : Continuations text start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (scan : v 11 ≠ 0)
    (state : ScanState v m ⟨len, len, ⟨false, pos, parent⟩::fs⟩) (small : fs.length < 36) :
    Advances text domain s v pc m (if len < pos then ⟨len, pos, ⟨false, pos, parent⟩::fs⟩
      else ⟨pos, parent, fs⟩) := by
  obtain ⟨fields, visits, lower⟩ := state.frames
  change Range v fs.length parent pos m at fields
  have endPos : pos < 2^32 := fields.resume ▸ read_fits m 4 _
  have hit := code.branch entry ram h input stack small state.depth visits fields
  rw [afterIf] at hit
  by_cases pending : len < pos
  · rw [if_pos ⟨scan, pending⟩] at hit
    rw [if_pos pending]
    exact ⟨_, hit, state.adjacent h stack (by rw [List.length_cons]; omega) endPos,
      ScanChanges.adjacent h⟩
  rw [if_neg (fun k => pending k.2)] at hit
  rw [if_neg pending]
  have loops : readLE m 4 (v 12+464) = Native.Scan.loops fs := by
    simpa [Native.Scan.loops] using state.loops
  have rest : Scanning v (saved v m) fs :=
    lower.keep fun i lo hi => stack.initial h i (by omega) (by omega)
  exact ⟨_, hit, rest.pop small (fields.size ▸ read_fits m 4 _) endPos
    ((stack.read h (by decide)).trans loops), (ScanChanges.spills h).restore⟩

private theorem Continuations.scanRepeat (code : Continuations text start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (scan : v 11 ≠ 0)
    (state : ScanState v m ⟨len, len, ⟨true, pos, parent⟩::fs⟩)
    (small : fs.length < 36) (count : Native.Scan.loops fs < 4) :
    Advances text domain s v pc m ⟨pos, parent, fs⟩ := by
  obtain ⟨fields, visits, lower⟩ := state.frames
  change Range v fs.length parent pos m at fields
  have loops : readLE m 4 (v 12+464) = Native.Scan.loops fs+1 := by
    simpa [Native.Scan.loops] using state.loops
  obtain ⟨w, regs, hit⟩ := code.count.enter (left := 0) code.toRanges entry ram h input
    stack small state.depth visits count loops
  rw [if_pos rfl] at hit
  have done := code.count.last (ordinal := 0) code.toRanges h stack small count regs hit fields
    (fun eq => (scan eq).elim)
  dsimp only [afterLast] at done
  rw [if_pos scan] at done
  have rest : Scanning v (unloop v fs.length (Native.Scan.loops fs) m) fs := by
    apply lower.keep
    intro i lo hi
    rw [unloop, counted, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
    exact stack.initial h i (by omega) (by omega)
  exact ⟨_, done, rest.pop small (fields.size ▸ read_fits m 4 _) (fields.resume ▸ read_fits m 4 _)
    (read_store _ _ _ _ (show Native.Scan.loops fs < 2^32 by omega)),
    (ScanChanges.unloop h small).restore⟩

/-- No grammar-specific header read is needed for an exhausted
range. The two native stack bounds imply the compiled array bound. -/
theorem Continuations.preflight (code : Continuations text start)
    (grammar : Grammar) (wire : List UInt8)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (scan : v 11 ≠ 0)
    (state : ScanState v m ⟨len, len, fs⟩) (ok : Valid wire.length ⟨len, len, fs⟩) :
    match grammar.step wire ⟨len, len, fs⟩ with
    | .inl .complete => ∃ t, Preserved v t ∧ t 10 = 1 ∧ Link.AtPC text domain s 21 pc t (saved v m)
    | .inr next => Valid wire.length next ∧ Advances text domain s v pc m next
    | _ => False := by
  have bounded : ifs fs ≤ 32 ∧ loops fs ≤ 4 := ⟨ok.2.2.1, ok.2.2.2⟩
  have depth := count_depth fs
  cases fs with
  | nil =>
    simp only [Grammar.step, if_true]
    refine code.endCode.finish code.image code.push code.pop entry ram h input
      ⟨?_, stack.field (by decide), ?_, state.depth⟩
    · have := stack.room; omega
    have := stack.apart
    omega
  | cons f fs =>
    rw [List.length_cons] at depth
    have small : fs.length < 36 := by omega
    obtain ⟨loop, resume, parent⟩ := f
    cases loop with
    | false =>
      have next : grammar.step wire ⟨len, len, ⟨false, resume, parent⟩::fs⟩ =
          .inr (if len < resume then ⟨len, resume, ⟨false, resume, parent⟩::fs⟩
            else ⟨resume, parent, fs⟩) := by
        by_cases adjacent : len < resume <;> simp [Grammar.step, adjacent]
      rw [next]
      exact ⟨grammar.valid_next ok next, code.scanIf entry ram h input stack scan state small⟩
    | true =>
      have count : loops fs < 4 := by
        have := bounded.2
        simp [loops] at this ⊢
        omega
      have next : grammar.step wire ⟨len, len, ⟨true, resume, parent⟩::fs⟩ =
          .inr ⟨resume, parent, fs⟩ := by simp [Grammar.step]
      rw [next]
      exact ⟨grammar.valid_next ok next, code.scanRepeat entry ram h input stack scan state small count⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
