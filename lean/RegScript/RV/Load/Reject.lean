import RegScript.RV.Load.Width

namespace RegScript.RVReadLiterals
open RV64 RestrictedC

set_option maxRecDepth 32768
set_option maxHeartbeats 1400000

private def restore (a : Alu) (s : Registers) (k : Nat) :
    Trace :=
      Spill.restore a (s 2) (fun t =>
        dispatch code.length (jalrTarget (t 1) 0) (put t 2 (a.plus (s 2) 640))
          (execute a code k)) spills s

private theorem drive_restore {r s : Registers} {f : Nat} {m after : RAM} (k : Nat)
    (room : f+640 < 2^64) (stack : r 2 = f+640) (sp : s 2 = f)
    (ret : ReturnAddress code.length (r 1)) (fits : ∀ i, r i < 2^64)
    (same : ∀ i, fixed i → s i = r i)
    (saved : ∀ p, f ≤ p → p < f+640 → after p = applyStores (Spill.saves r f spills) m p) :
    let run := (restore rv s k).drive after
    Returned r (s 10) run.1 ∧ run.2 = after := by
  have valid : ∀ x ∈ spills, x.2+8 ≤ 640 := by decide +kernel
  have restored := Spill.restore_fields fits valid (by decide +kernel) saved
  have endTrace : (restore rv s k).reaches
      (Spill.loads r f spills) (Returned r (s 10)) := by
    rw [restore, sp, show rv.plus f 640 = r 2 from (Nat.mod_eq_of_lt room).trans stack.symm]
    refine Spill.restore_eq (fields := spills) room (fun x hx => ⟨?_, fits _⟩) ?_
    · have := valid x hx
      omega
    refine return_to_caller (s := put (Spill.reset r spills s) 2 (r 2)) ret ?_ rfl _
    intro i stable
    by_cases pointer : i = 2
    · simp [put, pointer]
    rw [put, if_neg pointer]
    apply Spill.reset_eq
    by_cases other : fixed i
    · exact .inl (same i other)
    · right
      simp [volatile] at stable
      simp [spills]
      unfold fixed at other
      omega
  exact reaches_drive endTrace restored

theorem drive_return {r s : Registers} {f : Nat} {m after : RAM} (k : Nat)
    (room : f+640 < 2^64) (stack : r 2 = f+640) (sp : s 2 = f)
    (ret : ReturnAddress code.length (r 1)) (fits : ∀ i, r i < 2^64)
    (same : ∀ i, fixed i → s i = r i)
    (saved : ∀ p, f ≤ p → p < f+640 → after p = applyStores (Spill.saves r f spills) m p) :
    let run := (execute rv code (k+14) 128 s).drive after
    Returned r (s 10) run.1 ∧ run.2 = after := by
  have step (a : Alu) : execute a code (k+14) 128 s = restore a s k := by rfl
  rw [step]
  exact drive_restore k room stack sp ret fits same saved

theorem reject_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 127 s = execute a code k 128 (put s 10 (a.plus 0 0)) := by rfl

theorem drive_reject {r s : Registers} {f : Nat} {m after : RAM} (k : Nat)
    (room : f+640 < 2^64) (stack : r 2 = f+640) (sp : s 2 = f)
    (ret : ReturnAddress code.length (r 1)) (fits : ∀ i, r i < 2^64)
    (same : ∀ i, fixed i → s i = r i)
    (saved : ∀ p, f ≤ p → p < f+640 → after p = applyStores (Spill.saves r f spills) m p) :
    let run := (execute rv code (k+15) 127 s).drive after
    Returned r 0 run.1 ∧ run.2 = after := by
  have step (a : Alu) : execute a code (k+15) 127 s = restore a (put s 10 (a.plus 0 0)) k := by rfl
  rw [step]
  refine drive_restore (s := put s 10 (rv.plus 0 0)) k room stack sp ret fits ?_ saved
  intro i hi
  exact (if_neg (by unfold fixed at hi; omega : i ≠ 10)).trans (same i hi)

/-- A truncated nonempty literal header restores the caller and fails.
Only the spill area and the four-byte kind field have been written. -/
theorem drive_short {r : Registers} {m : RAM} {f n src : Nat} (k : Nat)
    (room : f+640 < 2^64) (stack : r 2 = f+640)
    (record : r 11+16 ≤ 2^64) (lit : r 13+12 ≤ 2^64)
    (length : readLE m 8 (r 11+8) = n) (positive : 0 < n)
    (pointer : readLE m 8 (r 11) = src)
    (stable : r 11+16 ≤ f ∨ f+640 ≤ r 11)
    (backed : src < f ∨ f+640 ≤ src)
    (apart : r 13+12 ≤ f ∨ f+640 ≤ r 13)
    (ret : ReturnAddress code.length (r 1)) (fits : ∀ i, r i < 2^64) :
    let byte := (m src).toNat
    let kind := byte%4
    let format := byte/4%4
    let width := if 1 < kind then zstdLiteralProgram.compressedBytes format
      else zstdLiteralProgram.rawBytes format
    let run := (linked readLiteralsBytes (k+43) r).drive m
    n < width → Returned r 0 run.1 ∧
      run.2 = storeLE (applyStores (Spill.saves r f spills) m) 4 (r 13+8) kind := by
  intro byte kind format width run short
  obtain ⟨j, t, budget, step, _, sp, _, _, _, _, _, _, _, _, stableRegs⟩ :=
    drive_checked_header (k+15) room stack record lit length positive pointer stable backed
  unfold run
  rw [step, if_pos short, show j = j-15+15 by omega]
  apply drive_reject (m := m) (j-15) room stack sp ret fits stableRegs
  intro p lo hi
  exact store_outside _ _ _ _ _ (by omega)

end RegScript.RVReadLiterals
