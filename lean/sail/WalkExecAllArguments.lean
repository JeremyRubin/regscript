import WalkExecAllCall
import WalkExecArgRecord

/-! The ID read leads to argument loading only after its optional
  BATCH debit. RESTORE installs the actual mask from the scanned
  directory. The caller's register view survives all three paths. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {k : Scope} {pos cursor fee : Nat} {b id arity kind : UInt8}
  {bs next rest : Bytes} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : Site} {policy take reader byte slice product bank : Nat} {atom : ReleaseControl.Atom}
  {args : List Arg}

variable {lengths storage : Nat}

/-- Exact memory after record selection, including the second receipt
    update on BATCH and the preservation mask on RESTORE. -/
def recordRAM (e : Main) (b id : UInt8) (m : RAM) (work : Work) (calls : UInt32) : RAM :=
  if b = 0x5d then Batch.update e.v m (Batch.unitCost work) (calls+1)
  else if b = 0x5e then Batch.preserve (poolBase e.v) m (readLE m 2 (row e.v id.toNat+24))
  else m

def Arguments (e : Main) (l : Site) (defs : List Routine) (k : Scope) (pos : Nat)
    (b id arity : UInt8) (bs : Bytes) (st : State) (s : Cpu) (a : RAM)
    (work : Work) (calls : UInt32) :=
  ∃ m, BeforeArgs e.v m a ∧
    let batch := b = 0x5d
    let next := recordRAM e b id m work calls
    let budget := if batch then Batch.unitCost work else work
    let count := if batch then calls+1 else calls
    let model := recordState st b
    (b = 0x5e → ∀ mask, e.dir.returns[id.toNat]? = some mask →
      readLE next 2 (e.v 2+10056) = 32767 ^^^ mask) ∧
    CallRegisters e.v next e.workspace e.width model.registers ∧
    model.remaining = budget.remaining.toNat ∧
    Selected e l defs k pos b id arity bs s next budget count

theorem Paid.arguments
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (id::bs) st s a z
      work calls cursor w)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (guard : Batch.Guard (loadLinked e.text 0) l)
    (invoke : Batch.Invoke e.text l) (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (ready : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (inputs : (arities e.dir)[id.toNat]? = some arity) (kind : IsCall b)
    (top : b = 0x5e → e.activation = .main) :
    if b = 0x5d ∧ (dispatchState st).remaining = 0 then e.result none s
    else Arguments e l defs k pos b id arity bs (dispatchState st) s a
      (Batch.unitCost work) (calls+1) := by
  obtain ⟨m, before, out⟩ :=
    paid.call code guard invoke execute entry decision parsed ready inputs kind top
  have visible := paid.data.2.regs.keep before entry space
  have clean (restore : b = 0x5e) (r : Register) : dirtyBit e.v m r.val = false := by
    unfold dirtyBit
    rw [before.dirtyWord entry]
    have clear : readLE a 2 (e.v 2+10056) = 0 := by
      simpa [Protected, top restore] using paid.data.2.«protected»
    exact paid.data.2.regs.view.clean r (by simp [ordinarySlot, clear])
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  have result := out.withRegisters (st := dispatchState st)
    (nextPost := fun t budget count =>
      CallRegisters e.v t e.workspace e.width (recordState (dispatchState st) b).registers ∧
      (recordState (dispatchState st) b).remaining = budget.remaining.toNat ∧
      Selected e l defs k pos b id arity bs s t budget count)
    entry space visible clean balance (fun _ _ _ _ regs credit selected => ⟨regs, credit, selected⟩)
  rw [balance]
  unfold RecordResult at result
  dsimp only at result
  split at result
  · rename_i batch
    split at result
    · rename_i short
      rw [if_pos ⟨batch, short⟩]
      exact paid.before.reject ⟨m, before.control.range, result.2⟩
    rename_i funded
    rw [if_neg (fun h => funded h.2)]
    refine ⟨m, before, ?_⟩
    subst b
    simp only [recordRAM, ↓reduceIte]
    exact ⟨fun bad => by contradiction, result.2.2⟩
  rename_i single
  rw [if_neg (fun h => single h.1)]
  refine ⟨m, before, ?_⟩
  split at result
  · rename_i restore
    simp only [recordRAM, if_pos, restore] at result ⊢
    refine ⟨fun _ mask found => ?_, result.2.2⟩
    obtain ⟨mem, directory, _, same⟩ := paid.before.metadata.table defs ready
    have facts := NanoBase.DirectorySpans.facts parsed
    have bound := (List.getElem?_eq_some_iff.mp inputs).choose
    rw [arities, List.length_map, facts.arities] at bound
    have rows := (before.control.table entry).trans same
    have saved := rows.rowBytes (b := id) (Nat.lt_of_lt_of_le bound facts.routines)
    have value : readLE m 2 (row e.v id.toNat+24) = mask :=
      (read_same _ _ (fun i lo hi => saved i (by omega) (by omega))).trans (directory.masks _ _ found)
    exact result.1.trans (congrArg (fun n => 32767 ^^^ n) value)
  rename_i direct
  simp only [recordRAM, single, direct, ↓reduceIte]
  exact ⟨fun bad => bad.elim, result.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
