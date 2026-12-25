import WalkMemory

/-! An exhausted reader in execution mode either finishes the
walker or resumes the exact next live native range. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Execute Native.Execute.FrameEnd

structure Continuations (text : List Nat) (start : Nat) : Prop extends Ranges text start where
  count : CountCode (loadLinked text 0) start
  revisit : Revisit (loadLinked text 0) start

variable {domain : Nat → Prop} {v : Registers} {pc p len start : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {f : FrameWords}
  {fs : List Native.Execute.Saved} {ids : List UInt8} {ctx : VM.Context}
  {wire : List UInt8} {st : VM.Machine}

/-- A resumed machine state includes the exact native continuation.
The VM payload is opaque here. Only the live walker fields are related
to concrete RAM by Resident. -/
def Resumes (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc : Nat)
    (state : Native.Execute.State) :=
  ∃ a, More text domain s v pc a ∧ Resident v a state

theorem Continuations.done (code : Continuations text start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m []) (stack : Stack domain v)
    (state : Resident v m ⟨len, len, [], ids.map UInt8.toNat⟩) :
    executionStep ctx wire (⟨len, len, [], ids.map UInt8.toNat⟩, st) = some (.inl st) ∧
    ∃ t, Preserved v t ∧ t 10 = 1 ∧ Link.AtPC text domain s 21 pc t (saved v m) := by
  refine ⟨executionStep_done .., code.endCode.finish code.image code.push code.pop entry ram
    h input ⟨?_, stack.field (by decide), ?_, state.depth⟩⟩
  · have := stack.room; omega
  have := stack.apart
  omega

private theorem Continuations.onIf (code : Continuations text start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (exec : v 11 = 0)
    (state : Resident v m ⟨len, len, f.view::fs, ids.map UInt8.toNat⟩)
    (small : fs.length < 36) (count : ids.length ≤ 4) (kind : f.visits.toNat = 0) :
    Resumes text domain s v pc (nextState f fs ids) := by
  obtain ⟨slot, _⟩ := state.frames
  have visits : readLE m 2 (v 12+12*fs.length+34) = 0 := slot.count.trans kind
  have run := code.branch entry ram h input stack small state.depth visits slot.range
  rw [afterIf, if_neg (fun k => k.1 exec)] at run
  have zero : f.visits = 0 := UInt16.toNat_inj.mp kind
  refine ⟨_, run, ?_⟩
  have mapped := state.popIf stack h small (by simpa)
  simpa [nextState, nextPC, nextLimit, again, zero, FrameWords.view] using mapped

private theorem Continuations.onRepeat (code : Continuations text start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (machine : Ordinals v) (exec : v 11 = 0)
    {ord : UInt8} {left : Nat}
    (state : Resident v m ⟨len, len, f.view::fs, ord.toNat::ids.map UInt8.toNat⟩)
    (small : fs.length < 36) (count : ids.length < 4) (kind : f.visits.toNat = left+1)
    (valid : 1 < f.visits.toNat → f.len.toUInt32 ≤ f.resume ∧ len = f.resume.toNat) :
    Resumes text domain s v pc (nextState f fs (ord::ids)) := by
  obtain ⟨slot, _⟩ := state.frames
  obtain ⟨active, _⟩ := state.ids
  have bound : (ids.map UInt8.toNat).length < 4 := by simpa
  obtain ⟨w, regs, hit⟩ := code.count.enter code.toRanges entry ram h input stack small
    state.depth (slot.count.trans kind) bound state.loops
  cases left with
  | zero =>
    rw [if_pos rfl] at hit
    have done := code.count.last code.toRanges h stack small bound regs hit slot.range
      (fun _ => ⟨machine, slot.outer⟩)
    dsimp only [afterLast] at done
    rw [if_neg (fun ne => ne exec)] at done
    have one : f.visits = 1 := UInt16.toNat_inj.mp kind
    refine ⟨_, done, ?_⟩
    have mapped := state.popRepeat stack h machine small bound
    simpa [nextState, nextPC, nextLimit, again, one, FrameWords.view] using mapped
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero _)] at hit
    obtain ⟨fits, endPos⟩ := valid (by omega)
    have ok : f.len.toNat ≤ f.resume.toNat := by
      simpa [UInt32.le_iff_toNat_le] using fits
    have done := code.revisit.again code.toRanges h stack machine small bound regs hit
      active slot.range.resume slot.width ok
    refine ⟨_, done, ?_⟩
    have again' : again f.visits = true := by simp [again, UInt16.lt_iff_toNat_lt, kind]
    have le : (1 : UInt16) ≤ f.visits := by simp [UInt16.le_iff_toNat_le, kind]
    have rem : (f.visits-1).toNat = k+1 := by rw [UInt16.toNat_sub_of_le _ _ le, kind]; rfl
    have mapped := state.revisit (left := k+1) stack h machine small bound
      (by have := f.visits.toNat_lt; omega)
    simpa [nextState, nextPC, nextLimit, machineOrdinal, again', FrameWords.view,
      UInt32.toNat_sub_of_le _ _ fits, endPos, rem] using mapped

/-- A nonempty saved stack in execution mode. The active ordinal
must exist for REPEAT. When a nested repeat ends its captured outer
ordinal must agree with the live enclosing slot. -/
theorem Continuations.execute (code : Continuations text start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (machine : Ordinals v) (exec : v 11 = 0)
    (state : Resident v m ⟨len, len, f.view::fs, ids.map UInt8.toNat⟩)
    (small : fs.length < 36) (count : ids.length ≤ 4)
    (active : f.visits.toNat > 0 → ids ≠ [])
    (valid : f.visits.toNat > 1 → f.len.toUInt32 ≤ f.resume ∧ len = f.resume.toNat)
    (outer : f.visits.toNat = 1 → ∀ x ∈ ids.tail.head?, x = f.outer) :
    ∃ next, executionStep ctx wire (⟨len, len, f.view::fs, ids.map UInt8.toNat⟩, st) =
        some (.inr (next, st)) ∧ Resumes text domain s v pc next := by
  refine ⟨nextState f fs ids, executionStep_resume ctx wire len st f fs ids
    (fun again => (valid again).1) outer, ?_⟩
  cases kind : f.visits.toNat with
  | zero => exact code.onIf entry ram h input stack exec state small count kind
  | succ left =>
    cases ids with
    | nil => exact (active (by omega) rfl).elim
    | cons ord ids =>
      rw [List.length_cons] at count
      exact code.onRepeat entry ram h input stack machine exec (ord := ord) (ids := ids)
        state small (by omega) kind valid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
