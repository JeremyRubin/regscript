import WalkExecAssignValue

/-! Replay a MOVE from a literal, an ordinal or a register. The source is read
  from the incoming file, so a register can be its own destination. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {width : Nat} {bs : Bytes} {b sel : UInt8} {xs : Bytes} {file : Register → Bytes}
  {st : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {call : ReleaseControl.Invoke ReleaseMachine.State}

theorem assignFrame (dir : ReleaseControl.Directory) (definition : Option Nat)
    (loops : Nat) (family : b.toNat / 16 = 11) :
    Extensions.reader dir definition loops b (0x15::sel::bs) =
      some (.ordinary (.op [0x15,sel] bs)) := by
  have plain : Extensions.opcode b (0x15::sel::bs) = none := by
    have empty : Extensions.opcode b [] = none :=
      (show ∀ i : Fin 256, let x := UInt8.ofFin i
        x.toNat / 16 = 11 → Extensions.opcode x [] = none by decide +kernel) b.toFin family
    unfold Extensions.opcode at empty ⊢
    split
    · rename_i op eq
      rw [eq] at empty
      contradiction
    rw [if_pos family]
    rfl
  rw [Extensions.reader, plain]
  have ne (n : UInt8) (small : n.toNat < 176) : b ≠ n := by rintro rfl; omega
  simp [ReleaseControl.frame, family, ne 0x5c (by decide), ne 0x5e (by decide),
    ne 0x5d (by decide), ne 0x53 (by decide)]
  change (Wire.policyFrame b (0x15::sel::bs)).bind
    (fun x => some (ReleaseControl.Frame.ordinary x)) = _
  simp [Wire.policyFrame]
  rfl

def copyFile (file : Register → Bytes) (b : UInt8) (value : Bytes) : Register → Bytes :=
  fun r => if r.val = b.toNat % 16 then value else file r

theorem copyFile.self (src : sel.toNat < 15) (known : file ⟨sel.toNat, src⟩ = xs)
    (same : b.toNat % 16 = sel.toNat) : copyFile file b xs = file := by
  funext r
  unfold copyFile
  rw [same]
  split
  · rename_i hit
    rw [show r = ⟨sel.toNat, src⟩ from Fin.ext hit, known]
  rfl

/-- A failed source aborts before the byte charge and write. -/
def CopyEffects (e : ReleaseControl.Effects ReleaseMachine.State) :=
  ∀ (ords : List Nat) (pos : Nat) (b sel : UInt8) (value : Option Bytes) (st : ReleaseMachine.State),
    b.toNat / 16 = 11 → b.toNat % 16 < 15 →
    SourceOp.value st.registers st.banks ords.head? sel = value →
    (∀ xs, value = some xs → xs.length ≤ 520) → st.code = [] →
    e.ordinary ords pos b [0x15,sel] st = value.bind fun xs =>
      meteredCost (VM.units xs.length) 0 {st with registers := copyFile st.registers b xs}

theorem AssignValue.release {ord : Option Nat} (value : AssignValue width file ord sel xs)
    (banks : List ReleaseMachine.Bank) :
    SourceOp.value file banks ord sel = some xs ∧ xs.length ≤ 520 := by
  cases value with
  | literal lo hi =>
    simp [SourceOp.value, SourceOp.immediateValue, lo, hi, show ¬sel.toNat < 15 by omega,
      show ¬64 ≤ sel.toNat by omega]
  | zero lo hi _ =>
    simp [SourceOp.value, SourceOp.immediateValue, lo, hi, show ¬sel.toNat < 15 by omega,
      show ¬64 ≤ sel.toNat by omega, show ¬sel.toNat < 32 by omega]
    exact Nat.le_trans (RestrictedC.zeroLength_bound _) (by decide)
  | ordinal index active => simp [SourceOp.value, SourceOp.immediateValue, index, active]
  | register src known fits => simp [SourceOp.value, src, known, fits]

theorem MeteredEffects.copy (model : MeteredEffects e) (effect : CopyEffects e)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    {ords : List Nat} (value : AssignValue width st.registers ords.head? sel xs)
    (ifs pos : Nat) (clean : st.code = []) :
    ReleaseReplay.enter e call ords ifs pos b st (.ordinary (.op [0x15,sel] bs)) =
      (meteredCost (1+VM.units xs.length) 1 {st with registers := copyFile st.registers b xs}).map .atom := by
  obtain ⟨read, fits⟩ := value.release st.banks
  rw [ReleaseReplay.enter, model.debit, ReleaseMachine.debit]
  split
  · rename_i funded
    simp only [Option.map_some, bind, Option.bind_some, model.dispatch,
      effect ords pos b sel (some xs) {st with remaining := st.remaining-1, dispatched := st.dispatched+1}
        family dst read (by intro ys eq; cases eq; exact fits) clean, pure, meteredCost,
      show VM.units xs.length ≤ st.remaining-1 ↔ 1+VM.units xs.length ≤ st.remaining by omega,
      Nat.sub_sub, Nat.add_zero]
    split <;> rfl
  simp [meteredCost, show ¬1+VM.units xs.length ≤ st.remaining by omega]

theorem MeteredEffects.copyRange (model : MeteredEffects e) (effect : CopyEffects e)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    {ords : List Nat} (value : AssignValue width st.registers ords.head? sel xs)
    (dir : ReleaseControl.Directory) (definition : Option Nat)
    (fuel pos : Nat) (d : ReleaseControl.Depth) (ifs : Nat)
    (clean : st.code = []) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::0x15::sel::bs) ords ifs st Extensions.reader =
      (meteredCost (1+VM.units xs.length) 1 {st with registers := copyFile st.registers b xs}).bind
        (fun state => ReleaseReplay.range dir definition e call fuel (pos+3) d bs ords ifs state Extensions.reader) := by
  rw [ReleaseReplay.range, assignFrame _ _ _ family]
  simp only [bind, Option.bind_some, model.copy effect family dst value ifs pos clean,
    Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
  rfl

theorem MeteredEffects.copyFailed (model : MeteredEffects e) (effect : CopyEffects e)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (dir : ReleaseControl.Directory) (definition : Option Nat)
    (fuel pos : Nat) (d : ReleaseControl.Depth) (ords : List Nat) (ifs : Nat)
    (read : SourceOp.value st.registers st.banks ords.head? sel = none) (clean : st.code = []) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::0x15::sel::bs) ords ifs st Extensions.reader = none := by
  rw [ReleaseReplay.range, assignFrame _ _ _ family]
  simp only [bind, Option.bind_some, ReleaseReplay.enter, model.debit, ReleaseMachine.debit]
  split
  · simp only [Option.map_some, Option.bind_some, model.dispatch,
      effect ords pos b sel none {st with remaining := st.remaining-1, dispatched := st.dispatched+1}
        family dst read (by simp) clean, Option.bind_none]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
