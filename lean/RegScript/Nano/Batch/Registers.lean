import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.WalkBatch
open ControlBranch

/-- A saved bit selects its post-call write before entering the callee.
Both edges use the same inner subtree. -/
private def capture (row : Layout w m) (work : Body m) : List (Fin w) → Body m
  | [] => work
  | i::is =>
    let next := capture row work is
    .branch (row.pin i) (next.seq (.literal (row.pin i) true)) (next.seq (.literal (row.pin i) false))

private theorem captured (row : Layout w m) (work : Body m) (is : List (Fin w)) (f : Frame m) :
    run (capture row work is) f =
      (run work f).map fun g => row.put g (fun i => if i∈is then row.get f i else row.get g i) := by
  induction is with
  | nil =>
    cases h : run work f <;> simp [capture,Layout.put_get,h]
  | cons i is ih =>
    rw [capture,run]
    cases h : f (row.pin i) <;> simp only [Bool.false_eq_true,if_false,if_true,run,ih]
    all_goals
      cases run work f with
      | none => rfl
      | some g =>
        simp only [Option.map_some,Option.bind_some,row.write,Option.some.injEq]
        apply congrArg (row.put g)
        funext j
        by_cases same : j=i <;> simp [same,Layout.get,h]

/-- Each non-result row is restored from the incoming frame. The return
mask is read before any argument registers can be overwritten. -/
private def shadows (regs : Fin 15 → Layout w m) (mask : Fin 15 → Fin m) (work : Body m) :
    List (Fin 15) → Body m
  | [] => work
  | i::is =>
    let next := shadows regs mask work is
    .branch (mask i) next (capture (regs i) next (List.finRange _))

def copied (regs : Fin 15 → Layout w m) (mask : Fin 15 → Bool) (old : Frame m) (result : Frame m) :
    List (Fin 15) → Frame m
  | [] => result
  | i::is =>
    let next := copied regs mask old result is
    if mask i then next else (regs i).put next ((regs i).get old)

private theorem shadows_eq (regs : Fin 15 → Layout w m) (mask : Fin 15 → Fin m)
    (work : Body m) (rows : List (Fin 15)) (f : Frame m) :
    run (shadows regs mask work rows) f =
      (run work f).map fun g => copied regs (f ∘ mask) f g rows := by
  induction rows with
  | nil => cases h : run work f <;> simp [shadows,h,copied]
  | cons i is ih =>
    rw [shadows,run,captured,ih]
    cases run work f <;> cases h : f (mask i) <;> simp [copied,h]

def restore (regs : Fin 15 → Layout w m) (mask : Fin 15 → Fin m) (work : Plan m) : Plan m :=
  .checked {
    body := fun _ => shadows regs mask (lower work) (List.finRange _)
    evaluate := fun f => (eval work f).map fun g => copied regs (f ∘ mask) f g (List.finRange _)
    correct := fun f => by rw [shadows_eq,correct]
  }

theorem restore_eq (regs : Fin 15 → Layout w m) (mask : Fin 15 → Fin m) (work : Plan m) (f : Frame m) :
    eval (restore regs mask work) f =
      (eval work f).map fun g => copied regs (f ∘ mask) f g (List.finRange _) := rfl

end RegScript.NanoBase.WalkBatch
