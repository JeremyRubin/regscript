import RegScript.CSourceLookbackSchedule
import RegScript.LookbackExecutionMeter
import RegScript.NativeExecute

namespace RegScript.CSource.Lookback.Execution

open Native.Execute (Saved State resume)

/-- The control stack's repeat back edges all have nonempty bodies. On a
nonterminal back edge the next step will therefore dispatch a header. -/
def Live (s : State) : Prop :=
  ∀ frame ∈ s.frames, 1 < frame.visitsLeft → 0 < frame.repeatLen ∧ 0 < frame.resume

structure WalkerState (α : Type) where
  control : State
  meter : ReadMeter
  machine : α

def WalkerState.rank (s : WalkerState α) : Nat :=
  3 * s.meter.work + s.control.frames.length + (decide (s.control.pc = s.control.limit)).toNat

/-- A successful execution header pays dispatch and either advances the
active reader or pushes one enclosing control frame. Handler-specific
refinements establish this interface. -/
def ValidHeader (header : WalkerState α → Option (WalkerState α)) : Prop :=
  ∀ s t, Live s.control → header s = some t →
    Live t.control ∧ t.meter.work < s.meter.work ∧ t.control.frames.length ≤ s.control.frames.length + 1

theorem validHeader_of_trace (tariff : Nat → Option FrameTariff)
    (header : WalkerState α → Option (WalkerState α))
    (trace : ∀ s t, Live s.control → header s = some t →
      Live t.control ∧ t.control.frames.length ≤ s.control.frames.length + 1 ∧
        ∃ events, runMeter tariff events s.meter = some t.meter ∧ 0 < vmWork events) :
    ValidHeader header := by
  intro s t safe ran
  obtain ⟨kept, stack, events, meterRan, charged⟩ := trace s t safe ran
  refine ⟨kept, ?_, stack⟩
  unfold runMeter at meterRan
  cases out : meter tariff events s.meter.resident s.meter.work with
  | none => simp [out] at meterRan
  | some result =>
    obtain ⟨slot, work⟩ := result
    rw [out] at meterRan
    have remaining : work = t.meter.work := congrArg ReadMeter.work (Option.some.inj meterRan)
    have bound := meter_vm_bound tariff events s.meter.resident slot s.meter.work work out
    omega

private theorem resume_live {s : State} {f : Saved} {outer : List Saved}
    (stack : s.frames = f :: outer) (safe : Live s) : Live (resume s f outer) := by
  have safeTail : ∀ g ∈ outer, 1 < g.visitsLeft → 0 < g.repeatLen ∧ 0 < g.resume :=
    fun g member => safe g (stack ▸ List.mem_cons_of_mem _ member)
  cases count : f.visitsLeft with
  | zero => simpa only [resume, count, Live] using safeTail
  | succ n =>
    cases n with
    | zero => simpa only [resume, count, Live] using safeTail
    | succ remaining =>
      intro frame member active
      simp only [resume, count, List.mem_cons] at member
      rcases member with rfl | inTail
      · exact safe f (stack ▸ List.mem_cons_self) (by omega)
      · exact safeTail frame inTail active

private theorem resume_rank {s : WalkerState α} {f : Saved} {outer : List Saved}
    (stack : s.control.frames = f :: outer) (endOfRange : s.control.pc = s.control.limit)
    (safe : Live s.control) :
    ({s with control := resume s.control f outer} : WalkerState α).rank < s.rank := by
  cases count : f.visitsLeft with
  | zero =>
    have endFlag := Bool.toNat_le (decide (f.resume = f.parentEnd))
    simp only [WalkerState.rank, resume, count, stack, endOfRange, decide_true, Bool.toNat_true,
      List.length_cons]
    omega
  | succ n =>
    cases n with
    | zero =>
      have endFlag := Bool.toNat_le (decide (f.resume = f.parentEnd))
      simp only [WalkerState.rank, resume, count, stack, endOfRange, decide_true, Bool.toNat_true,
        List.length_cons]
      omega
    | succ remaining =>
      obtain ⟨body, stop⟩ := safe f (stack ▸ List.mem_cons_self) (by omega)
      have rewind : f.resume - f.repeatLen ≠ f.resume := by omega
      simp [WalkerState.rank, resume, count, stack, endOfRange, rewind]

private theorem header_rank {header : WalkerState α → Option (WalkerState α)} (correct : ValidHeader header)
    {s t : WalkerState α} (safe : Live s.control) (step : header s = some t) : t.rank < s.rank := by
  have ⟨_, debit, stack⟩ := correct s t safe step
  have endFlag := Bool.toNat_le (decide (t.control.pc = t.control.limit))
  unfold WalkerState.rank
  omega

/-- Once in execution mode, `walk_step` either runs a charged header,
rewinds a live repeat, or closes one control frame. A rejected header
ends the run before another transition. -/
inductive Run (header : WalkerState α → Option (WalkerState α)) :
    WalkerState α → Nat → Option (WalkerState α) → Prop where
  | resumeFrame {s f outer n out} (atEnd : s.control.pc = s.control.limit)
      (stack : s.control.frames = f :: outer)
      (rest : Run header {s with control := resume s.control f outer} n out) : Run header s (n + 1) out
  | dispatch {s t n out} (inside : s.control.pc ≠ s.control.limit) (step : header s = some t)
      (rest : Run header t n out) : Run header s (n + 1) out
  | rejected {s} (inside : s.control.pc ≠ s.control.limit) (step : header s = none) :
      Run header s 0 none
  | complete {s} (atEnd : s.control.pc = s.control.limit) (stack : s.control.frames = []) :
      Run header s 0 (some s)

/-- Count continuing execution steps, including free frame pops and
back edges. The budget bound also covers a late rejection. The final
complete or rejected step needs one additional walk_step call. -/
theorem run_bounded (header : WalkerState α → Option (WalkerState α))
    (correct : ValidHeader header) (s : WalkerState α) (safe : Live s.control) :
    ∃ n ≤ s.rank, ∃ result, Run header s n result := by
  by_cases atEnd : s.control.pc = s.control.limit
  · cases stack : s.control.frames with
    | nil => exact ⟨0, Nat.zero_le _, some s, .complete atEnd stack⟩
    | cons f outer =>
      have next := resume_live stack safe
      have smaller := resume_rank stack atEnd safe
      obtain ⟨n, budget, out, rest⟩ := run_bounded header correct
        {s with control := resume s.control f outer} next
      exact ⟨n + 1, by omega, out, .resumeFrame atEnd stack rest⟩
  · cases step : header s with
    | none => exact ⟨0, Nat.zero_le _, none, .rejected atEnd step⟩
    | some t =>
      have smaller := header_rank correct safe step
      obtain ⟨n, budget, out, rest⟩ := run_bounded header correct t (correct s t safe step).1
      exact ⟨n + 1, by omega, out, .dispatch atEnd step rest⟩
termination_by s.rank

/-- An admitted execution starts without saved frames. The number of
continuing transitions is bounded by three times its remaining work,
plus one for starting at the end of an empty program. -/
theorem run_from_start (header : WalkerState α → Option (WalkerState α))
    (correct : ValidHeader header) (s : WalkerState α) (empty : s.control.frames = []) :
    ∃ n ≤ 3 * s.meter.work + 1, ∃ result, Run header s n result := by
  have safe : Live s.control := by simp [Live, empty]
  obtain ⟨steps, bound, result, ran⟩ := run_bounded header correct s safe
  have endFlag := Bool.toNat_le (decide (s.control.pc = s.control.limit))
  simp only [WalkerState.rank, empty, List.length_nil, Nat.add_zero] at bound
  exact ⟨steps, by omega, result, ran⟩

end RegScript.CSource.Lookback.Execution
