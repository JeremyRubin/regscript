import RegScript.NativeWalkSimulation

namespace RegScript.Native.Execute
open VM Wire

/-- Reader ranges obtained by decoding physical headers from the root.
Every branch contributes both arms, independently of its chosen condition. -/
inductive Window (wire : Bytes) : Nat → Nat → Prop where
  | root : Window wire 0 wire.length
  | op {pc hi h tail args rest} : Window wire pc hi →
      rangeBytes wire pc hi = h :: tail → frame h tail = some (.op args rest) →
      Window wire (pc + 1 + args.length) hi
  | loopBody {pc hi h tail n body rest} : Window wire pc hi →
      rangeBytes wire pc hi = h :: tail → frame h tail = some (.loop n body rest) →
      Window wire (pc + 3) (pc + 3 + body.length)
  | loopRest {pc hi h tail n body rest} : Window wire pc hi →
      rangeBytes wire pc hi = h :: tail → frame h tail = some (.loop n body rest) →
      Window wire (pc + 3 + body.length) hi
  | branchYes {pc hi h tail sel width yes no rest} : Window wire pc hi →
      rangeBytes wire pc hi = h :: tail → frame h tail = some (.branch sel width yes no rest) →
      Window wire (pc + width) (pc + width + yes.length)
  | branchNo {pc hi h tail sel width yes no rest} : Window wire pc hi →
      rangeBytes wire pc hi = h :: tail → frame h tail = some (.branch sel width yes no rest) →
      Window wire (pc + width + yes.length) (pc + width + yes.length + no.length)
  | branchRest {pc hi h tail sel width yes no rest} : Window wire pc hi →
      rangeBytes wire pc hi = h :: tail → frame h tail = some (.branch sel width yes no rest) →
      Window wire (pc + width + yes.length + no.length) hi

private theorem covered {wire tail : Bytes} {pc hi : Nat} {h : UInt8}
    (bytes : rangeBytes wire pc hi = h :: tail) : pc + 1 + tail.length ≤ hi := by
  have len := congrArg List.length bytes
  simp [rangeBytes] at len
  omega

theorem Window.bounds {wire : Bytes} {pc hi : Nat} (win : Window wire pc hi) :
    pc ≤ hi ∧ hi ≤ wire.length := by
  induction win with
  | root => simp
  | op parent bytes parsed ih =>
    have parts := frame_partitions _ _ _ parsed
    have len := congrArg List.length parts
    simp only [List.length_append] at len
    have := covered bytes
    omega
  | loopBody parent bytes parsed ih
  | loopRest parent bytes parsed ih
  | branchYes parent bytes parsed ih
  | branchNo parent bytes parsed ih
  | branchRest parent bytes parsed ih =>
    obtain ⟨pre, width, part⟩ := frame_partitions _ _ _ parsed
    have len := congrArg List.length part
    simp only [List.length_append] at len
    have := covered bytes
    omega

/-- A saved frame must permit its continuation, and a frame with visits
remaining after the current one must permit the next body visit. -/
def Saved.windows (wire : Bytes) (f : Saved) : Prop :=
  Window wire f.resume f.parentEnd ∧
    (1 < f.visitsLeft → Window wire (f.resume - f.repeatLen) f.resume)

structure Windows (wire : Bytes) (s : State) : Prop where
  current : Window wire s.pc s.limit
  saved : ∀ f ∈ s.frames, f.windows wire

theorem Windows.start (wire : Bytes) : Windows wire ⟨0, wire.length, [], []⟩ :=
  ⟨.root, by simp⟩

private theorem resume_windows {wire : Bytes} {s : State} {f fs} (wins : Windows wire s)
    (stack : s.frames = f :: fs) : Windows wire (resume s f fs) := by
  have frames := wins.saved
  rw [stack, List.forall_mem_cons] at frames
  obtain ⟨⟨after, revisit⟩, parent⟩ := frames
  match eq : f.visitsLeft with
  | 0 => simpa [resume, eq] using (Windows.mk (s := ⟨_, _, _, s.ordinals⟩) after parent)
  | 1 => simpa [resume, eq] using (Windows.mk (s := ⟨_, _, _, restore f.outerOrdinal s.ordinals⟩) after parent)
  | n+2 =>
    rw [resume, eq]
    have body := revisit (by omega)
    exact ⟨body, by simp only [List.forall_mem_cons]; exact ⟨⟨after, fun _ => body⟩, parent⟩⟩

/-- The fetch, frame geometry, and all frame jumps preserve syntactic
windows, including ordinary opcodes with arbitrary variable-width operands. -/
theorem Windows.next {wire : Bytes} {s t : State} {ctx : Context} {st v : Machine}
    (safe : Windows wire s) (ran : executionStep ctx wire (s, st) = some (.inr (t, v))) :
    Windows wire t := by
  unfold executionStep at ran
  change (if s.pc = s.limit then match s.frames with
    | [] => some (Sum.inl st)
    | f :: fs => some (Sum.inr (resume s f fs, st))
    else match rangeBytes wire s.pc s.limit with
    | [] => none
    | _ :: _ => _) = some (Sum.inr (t,v)) at ran
  by_cases boundary : s.pc = s.limit
  · rw [if_pos boundary] at ran
    cases fs : s.frames with
    | nil => simp [fs] at ran
    | cons f rest =>
      rw [fs] at ran
      cases ran
      exact resume_windows safe fs
  rw [if_neg boundary] at ran
  cases bytes : rangeBytes wire s.pc s.limit with
  | nil => simp [bytes] at ran
  | cons h tail =>
    rw [bytes] at ran
    simp only [CHeader.fromAction_eq] at ran
    cases charged : st.debit 1 with
    | none => simp [charged] at ran
    | some paid =>
      simp only [charged, bind, Option.bind_some] at ran
      cases parsed : frame h tail with
      | none => simp [parsed] at ran
      | some fr =>
        rw [parsed] at ran
        cases fr with
        | success => contradiction
        | op args rest =>
          dsimp only at ran
          cases op : Walker.stepWithSite (Native.selectAt wire s.ordinals s.pc) ctx s.ordinals s.pc h args paid with
          | none => simp [op] at ran
          | some m =>
            rw [op] at ran
            cases ran
            exact ⟨.op safe.current bytes parsed, safe.saved⟩
        | loop count body rest =>
          have start := Window.loopBody safe.current bytes parsed
          have after := Window.loopRest safe.current bytes parsed
          by_cases room : loops s.frames < 4 ∧ 2 ≤ count.toNat ∧ 0 < body.length
          · simp only [room.1, room.2.1, room.2.2, decide_true, Bool.and_self, guard, ↓reduceIte,
              pure, Option.bind_some] at ran
            cases eq : paid.debit (units body.length) <;> rw [eq] at ran <;> try contradiction
            cases ran
            exact ⟨start, by
              simp only [List.forall_mem_cons]
              exact ⟨⟨after, fun _ => by simpa using start⟩, safe.saved⟩⟩
          · simp [guard, failure, and_assoc, room] at ran
        | branch sel width yes no rest =>
          have left := Window.branchYes safe.current bytes parsed
          have right := Window.branchNo safe.current bytes parsed
          have after := Window.branchRest safe.current bytes parsed
          have saved : ∀ f ∈ (⟨s.limit, s.pc + width + yes.length + no.length, 0, 0, 0⟩ : Saved) :: s.frames,
              f.windows wire := by
            rw [List.forall_mem_cons]
            exact ⟨⟨after, by simp⟩, safe.saved⟩
          by_cases room : ifs s.frames < 32
          · simp only [guard, room, ↓reduceIte, pure, Option.bind_some] at ran
            cases src : paid.source s.ordinals.head? sel with
            | none => rw [src] at ran; contradiction
            | some bs =>
              rw [src] at ran
              cases bs with
              | nil => cases ran; exact ⟨right, saved⟩
              | cons b bs =>
                by_cases one : b = 1
                · subst b; cases bs <;> cases ran; exact ⟨left, saved⟩
                · simp [one] at ran
          · simp [guard, failure, room] at ran

end RegScript.Native.Execute
