import RegScript.RV.Verifier.Receipt

/-! Compose the pooled call, shared entry checks, internal return and
balance commit in one address space. -/
namespace RegScript.RV64.Verifier.Pooled

structure Call (r : Registers) : Prop extends Caller r where
  destinations : Destinations r
  provided : r 15 ≠ 0
  workspace : r 10 + 3072 ≤ 2^64
  verifier : r 11 + 32 ≤ 2^64
  count : r 13 < 2^64
  error : separate r (r 10) 3072

def initialized (m : RAM) (r : Registers) := initial (start m r) (args r)

variable {r : Registers} {m : RAM} {drive : Trace → RAM → Trace × RAM}

theorem Call.inputs (h : Call r) : Inputs (args r) := by
  refine ⟨h.workspace, h.verifier, h.count, ?_⟩
  change frame r + 4 + 20 ≤ 2^64
  have := h.toCaller.top
  have := h.stack
  omega

theorem Call.stack_saved (h : Call r) (m : RAM) :
    consistent (restoreReads r) (initialized m r) := by
  apply h.toCaller.restore m
  have localResult : separate r (frame r + 4) 20 := Or.inr (Or.inl (by omega))
  intro p lo hi
  have first := clear_intact (applyStores (Spill.saves r (frame r) saved) m) h.receipt p lo hi
  have second := clear_intact (start m r) localResult p lo hi
  change resetWorkspace (clearReceipt (start m r) (frame r+4)) (r 10) p = _
  unfold resetWorkspace
  split
  · exact second.trans first
  have away := h.error
  unfold separate at away
  rw [store_outside _ _ _ _ _ (by omega)]
  exact second.trans first

def Failure (drive : Trace → RAM → Trace × RAM) (r : Registers) (m final : RAM)
    (fuel : Nat) : Prop :=
  ∀ k, Rejected drive (args r) final k
    (drive (execute rv code (k+fuel) inputBase (args r)) (start m r))

theorem argument_failure (handle : Handles drive (args r)) (h : Call r)
    (bad : invalid (args r) (initialized m r)) : Failure drive r m (initialized m r) 19 := by
  intro k
  exact ((verifyInput handle (start m r) k h.inputs).resolve_right (fun live => live.1 bad)).2

/-- The shared call's return lands at the actual balance update. -/
theorem resume_rejected {final : RAM} {k : Nat} {out : Trace × RAM}
    (failed : Rejected drive (args r) final k out) :
    ∃ s n, Preserved (args r) s ∧ s 10 = 0 ∧ k ≤ n ∧
      out = drive (execute rv code n 21 s) final := by
  obtain ⟨s, n, keep, zero, spare, route⟩ := failed
  have target : jalrTarget (args r 1) 0 = address 21 :=
    target_aligned (by change address 21 < _; decide) (by change address 21 % 4 = _; decide)
  rw [target, code_length, dispatch, if_neg (by decide), if_pos (by decide)] at route
  exact ⟨s, n, keep, zero, spare, route⟩

theorem drive_failure {fuel : Nat} {final : RAM} (h : Call r)
    (failed : Failure Trace.drive r m final fuel) (saved : consistent (restoreReads r) final)
    (k : Nat) :
    let out := (execute rv code (k+(fuel+39)) 5 r).drive m
    Returned r 0 out.1 ∧ out.2 = updated r final 0 := by
  obtain ⟨n, room, call⟩ := drive_enter h.toBounds h.provided m (k+23+fuel)
  obtain ⟨s, j, keep, zero, spare, ret⟩ := resume_rejected (failed (n-fuel))
  have epilogue := drive_commit h.toCaller h.destinations saved
    keep (Or.inl zero) (j-23)
  rw [show n-fuel+fuel = n by omega] at ret
  dsimp only at epilogue ⊢
  rw [show j-23+23 = j by omega, zero, ← ret, ← call,
    show k+23+fuel+16 = k+(fuel+39) by omega] at epilogue
  exact epilogue

theorem drive_reject (h : Call r) (bad : invalid (args r) (initialized m r)) (k : Nat) :
    let out := (execute rv code (k+58) 5 r).drive m
    Returned r 0 out.1 ∧ out.2 = updated r (initialized m r) 0 :=
  drive_failure h (argument_failure
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ h bad) (h.stack_saved m) k

end RegScript.RV64.Verifier.Pooled
