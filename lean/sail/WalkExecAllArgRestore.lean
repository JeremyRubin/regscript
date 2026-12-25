import WalkExecAllArgSaved
import WalkExecAllArguments

/-! At a RESTORE return, clearing the dirty mask reveals the callee's
    resident results in the returned slots and the caller's resident
    originals in all other slots. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {v : Registers} {returns lengths storage : Nat}
  {original result : Register → Bytes} {st : State}

theorem returnedSlot (mask : readLE m 2 (v 2+10056) = 32767 ^^^ returns)
    (r : Register) : ordinarySlot v m r.val ↔ returns.testBit r.val = true := by
  have bit : (32767 ^^^ returns).testBit r.val = !returns.testBit r.val := by
    rw [Nat.testBit_xor, show (32767 : Nat) = 2^15 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [r.isLt]
  unfold ordinarySlot
  rw [mask]
  constructor
  · intro zero
    have atBit := congrArg (fun x : Nat => x.testBit r.val) zero
    simpa [Nat.testBit_and, Nat.testBit_two_pow, bit] using atBit
  intro returned
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases eq : r.val = i
  · subst i
    simp [Nat.testBit_and, bit, returned]
  simp [Nat.testBit_and, eq]

private theorem residentView
    (live : ∀ r : Register, SlotValue e.v a e.workspace e.width r.val false (result r))
    (cleared : readLE z 2 (e.v 2+10058) = 0)
    (resident : ∀ i, e.workspace+2016 ≤ i → i < e.workspace+4080+15*e.width → z i = a i) :
    RegisterView e.v z e.workspace e.width result := by
  have clean (r : Register) : dirtyBit e.v z r.val = false := by simp [dirtyBit, cleared]
  refine ⟨fun r _ => clean r, ?_⟩
  intro r
  rw [clean]
  have val := live r
  have := CellWrite.residentBound (index := r.val) (width := e.width) r.isLt
  have : (result r).length ≤ e.width := val.fits
  apply val.keep
  · intro i lo hi
    simp only [regLength, Bool.false_eq_true, ↓reduceIte] at lo hi
    exact resident i (by omega) (by omega)
  intro i lo hi
  simp only [regBytes, CellWrite.residentPtr, Bool.false_eq_true, ↓reduceIte] at lo hi
  exact resident i (by omega) (by omega)

theorem ArgSaved.restore (saved : ArgSaved e a m)
    (mask : readLE m 2 (e.v 2+10056) = 32767 ^^^ returns)
    (input : RegisterView e.v m e.workspace e.width original)
    (clean : ∀ r : Register, dirtyBit e.v m r.val = false)
    (current : RegisterView e.v a e.workspace e.width result)
    (cleared : readLE z 2 (e.v 2+10058) = 0)
    (resident : ∀ i, e.workspace+2016 ≤ i → i < e.workspace+4080+15*e.width → z i = a i) :
    RegisterView e.v z e.workspace e.width
      (fun r => if returns.testBit r.val then result r else original r) := by
  refine residentView ?_ cleared resident
  intro r
  split
  · rename_i bit
    have ordinary := (returnedSlot (saved.mask.trans mask) r).mpr bit
    have val := current.live r
    rw [current.clean r ordinary] at val
    exact val
  rename_i bit
  have old := input.live r
  rw [clean r] at old
  exact saved.slot r (mt (returnedSlot mask r).mp bit) old

theorem ArgSaved.clobber (saved : ArgSaved e a m)
    (mask : readLE m 2 (e.v 2+10056) = 0)
    (current : RegisterView e.v a e.workspace e.width result)
    (cleared : readLE z 2 (e.v 2+10058) = 0)
    (resident : ∀ i, e.workspace+2016 ≤ i → i < e.workspace+4080+15*e.width → z i = a i) :
    RegisterView e.v z e.workspace e.width result := by
  refine residentView ?_ cleared resident
  intro r
  have val := current.live r
  rw [current.clean r (by simp [ordinarySlot, saved.mask, mask])] at val
  exact val

theorem Protected.empty (caller : Protected e a) (empty : e.activation.stack = []) :
    readLE a 2 (e.v 2+10056) = 0 := by
  cases active : e.activation with
  | main => simpa [Protected, active] using caller
  | routine => simp [active, Activation.stack] at empty

theorem recordRAM.clean (entry : DequeCaller e.domain e.v e.caller e.pc)
    (before : BeforeArgs e.v m a) (cells : Cells e lengths storage st a)
    (main : e.activation = .main) (b id : UInt8) (work : Work) (calls : UInt32)
    (r : Register) :
    dirtyBit e.v (recordRAM e b id m work calls) r.val = false := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have same : readLE (recordRAM e b id m work calls) 2 (e.v 2+10058) =
      readLE m 2 (e.v 2+10058) := by
    apply read_same
    intro i lo hi
    unfold recordRAM
    split
    · exact Batch.update_outside _ _ _ _ _ (by omega)
    split
    · exact store_outside _ _ _ _ _ (by unfold poolBase; omega)
    rfl
  unfold dirtyBit
  rw [same, before.dirtyWord entry]
  have clear := cells.«protected».empty (by rw [main]; rfl)
  exact cells.regs.view.clean r (by simp [ordinarySlot, clear])

/-- Direct and batched calls preserve the caller's hidden resident slots. -/
theorem recordRAM.saved {p len : Nat} (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (before : BeforeArgs e.v m a) (caller : Protected e a)
    {b : UInt8} (other : b ≠ 0x5e) (id : UInt8) (work : Work) (calls : UInt32) :
    Protected e (recordRAM e b id m work calls) := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have := space.machine
  have away := space.away
  unfold OutsideWrite at away
  apply caller.trans
  apply ArgSaved.keep
  intro i region
  refine Eq.trans ?_ (before i (by omega) (by omega) (by omega))
  unfold recordRAM
  rw [if_neg other]
  split
  · exact Batch.update_outside _ _ _ _ _ (by omega)
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
