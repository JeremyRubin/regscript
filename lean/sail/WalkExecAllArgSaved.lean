import WalkExecAllArgBankState

/-! The register view follows a dirty bit into shadow storage. RESTORE
    also needs the original resident bytes behind that shadow, including
    when the argument and the callee both overwrite the same register. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {w t : Registers} {p len src n index : Nat} {work : Work}

structure ArgSaved (e : Main) (a m : RAM) : Prop where
  mask : readLE a 2 (e.v 2+10056) = readLE m 2 (e.v 2+10056)
  slot : ∀ (r : Register) {xs}, ¬ ordinarySlot e.v m r.val →
    SlotValue e.v m e.workspace e.width r.val false xs →
    SlotValue e.v a e.workspace e.width r.val false xs

theorem ArgSaved.refl : ArgSaved e m m := ⟨rfl, fun _ _ _ h => h⟩

theorem ArgSaved.trans (later : ArgSaved e z a) (first : ArgSaved e a m) : ArgSaved e z m := by
  refine ⟨later.mask.trans first.mask, ?_⟩
  intro r xs special val
  exact later.slot r (by unfold ordinarySlot; rw [first.mask]; exact special) (first.slot r special val)

private theorem ArgSaved.resident
    (mask : readLE a 2 (e.v 2+10056) = readLE m 2 (e.v 2+10056))
    (same : ∀ i, (e.workspace+2016 ≤ i ∧ i < e.workspace+2046) ∨
      (e.workspace+4080 ≤ i ∧ i < e.workspace+4080+15*e.width) → a i = m i) :
    ArgSaved e a m := by
  refine ⟨mask, ?_⟩
  intro r xs _ val
  have := CellWrite.residentBound (index := r.val) (width := e.width) r.isLt
  have : xs.length ≤ e.width := val.fits
  apply val.keep
  · intro i lo hi
    simp only [regLength, Bool.false_eq_true, ↓reduceIte] at lo hi
    exact same i (by omega)
  intro i lo hi
  simp only [regBytes, CellWrite.residentPtr, Bool.false_eq_true, ↓reduceIte] at lo hi
  exact same i (by omega)

theorem ArgSaved.keep (same : SameRegisters e.v e.workspace e.width a m) : ArgSaved e a m :=
  .resident (read_same _ _ (fun i lo hi => same i (.inl (by omega))))
    (fun i region => same i (.inr (.inr region)))

theorem ArgSaved.charge
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len) :
    ArgSaved e (receipt w m work) m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := visit.machine
  have := space.machine
  exact .keep (fun i region => receipt_outside _ _ _ _ (by omega))

theorem ArgSaved.write
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : RegisterSpace e.domain e.v e.workspace e.width)
    (sp : t 2+176 = w 2) (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot e.v m index → n ≤ e.width) :
    ArgSaved e (registerRAM e.v t m e.workspace e.width index src n) m := by
  have writes := ArgWrites.write (p := src) (workspace := e.workspace)
    visit space.toWriteSpace sp small bound fits
  have := visit.stack
  have := visit.low
  have := space.room
  have away := space.away
  unfold OutsideWrite at away
  have mask : readLE (registerRAM e.v t m e.workspace e.width index src n) 2 (e.v 2+10056) =
      readLE m 2 (e.v 2+10056) := read_same _ _ fun i lo hi =>
    writes.localByte visit entry space i (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases ordinary : ordinarySlot e.v m index
  · refine ⟨mask, ?_⟩
    intro r xs special val
    exact val.other visit space sp small bound fits r.isLt (by rintro rfl; contradiction)
  apply ArgSaved.resident mask
  intro i loc
  rw [registerRAM, if_neg ordinary]
  have := CellWrite.residentBound (index := index) (width := 520) small
  rw [CellWrite.shadowRAM.keep (by unfold CellWrite.payload; omega) (by omega)
    (by unfold poolBase; omega)]
  exact CellWrite.saved.keep (by omega) (by unfold CellWrite.base; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
