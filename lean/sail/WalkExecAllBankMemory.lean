import WalkExecAllPushWrites
import WalkExecAllPushArea
import WalkExecAllBaseSource
import WalkExecAllBankRows

/-! A bank edit touches one row's front and length, optional
  callee scratch, and at most one physical slot. The same footprint
  covers a pop, an append, a full ring overwrite and an indexed edit. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}

def BankTouch (v : Registers) (id : Nat) (a m : RAM) :=
  ∀ j, (j < v 2-writerDepth ∨ v 2 ≤ j) →
    (j < poolBase v+24 * id+8 ∨ poolBase v+24 * id+16 ≤ j) → a j = m j

theorem BankTouch.control (same : BankTouch e.v id a m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (small : id < 64) : PushWrites e (e.v 2) a m := by
  unfold BankTouch poolBase at same
  have entry := handler.ctrl.entry
  have := entry.machine
  have := entry.high
  have := entry.top
  have := handler.space.wire
  have := handler.space.rom
  have := handler.space.cells
  have := handler.origin
  refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j lo _ outside => same j (by omega) (by omega)
  · exact fun j lo hi => same j (by omega) (by omega)
  · exact fun j lo hi => same j (by omega) (by omega)
  · exact fun j lo hi => same j (by omega) (by omega)
  · exact fun j region => same j (by omega) (by omega)
  intro j byte _
  have := byte.stack
  exact same j (by omega) (by omega)

private theorem PushWrites.append (last : PushWrites e (e.v 2) a z)
    (prior : PushWrites e (e.v 2) z m) : PushWrites e (e.v 2) a m :=
  ⟨last.top,
    fun j lo hi away => (last.stack j lo hi away).trans (prior.stack j lo hi away),
    fun j lo hi => (last.machine j lo hi).trans (prior.machine j lo hi),
    fun j lo hi => (last.wire j lo hi).trans (prior.wire j lo hi),
    fun j lo hi => (last.rom j lo hi).trans (prior.rom j lo hi),
    fun j live => (last.regs j live).trans (prior.regs j live),
    fun j live away => (last.caller j live away).trans (prior.caller j live away)⟩

private theorem PushProtected.control {dest len : Nat}
    (safe : PushProtected e lengths i dest len b) :
    PushWrites e (e.v 2) (PushOp.copied m b lengths i dest p len) m :=
  ⟨Nat.le_refl _, fun k lo hi _ => PushOp.copied.keep (safe.stack k (by omega) hi),
    fun k lo hi => PushOp.copied.keep (safe.machine k lo hi),
    fun k lo hi => PushOp.copied.keep (safe.wire k lo hi),
    fun k lo hi => PushOp.copied.keep (safe.rom k lo hi),
    fun k region => PushOp.copied.keep (safe.regs k region),
    safe.caller _ _ (fun _ away => PushOp.copied.keep away)⟩

theorem bankSlotOutside
    (data : Cells e lengths storage st m)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (decl : (residentBanks e.dir.banks)[id]? = some b) (valid : i < b.capacity)
    (byte : PushOp.SlotByte b lengths storage i j) :
    (j < e.v 2-execStackDepth ∨ e.v 2+22576 ≤ j) ∧
    (j < e.v 10 ∨ e.v 10+352 ≤ j) ∧
    (j < e.workspace+1036 ∨ e.workspace+1066 ≤ j) ∧
    (j < e.workspace+3080 ∨ e.workspace+3080+15*e.width ≤ j) := by
  rcases byte with payload | ⟨side, lo, hi⟩
  · obtain ⟨low, high⟩ := (data.rows.placement decl).slot (storage := storage) valid
    have := data.backing.stack
    have := data.backing.machine
    have := data.backing.workspace
    omega
  obtain ⟨empty, ptr⟩ := data.rows.side side
  rw [empty] at decl
  have cap : b.capacity = 1000 := by
    cases id with
    | zero => cases decl; rfl
    | succ => contradiction
  have := space.cells
  have gap := arena.safe.2
  unfold workspaceSize at gap
  omega

/-- The new bytes are witnessed by the actual memmove source, after
    the optional length stores. The source itself may alias a slot. -/
structure BankMemory (e : Main) (id lengths storage : Nat) (b : ReleaseDirectory.Bank)
    (change : Option (Nat × Bytes)) (a m : RAM) : Prop where
  control : PushWrites e (e.v 2) a m
  rows : ∀ j, poolBase e.v ≤ j → j < poolBase e.v+1536 →
    (j < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+16 ≤ j) → a j = m j
  stable : ∀ j, (j < e.v 2-execStackDepth ∨ e.v 2+22576 ≤ j) →
    (∀ i xs, change = some (i, xs) → ¬ PushOp.SlotByte b lengths storage i j) → a j = m j
  installed : ∀ i xs, change = some (i, xs) →
    i < b.capacity ∧ PushOp.Accepts lengths b xs.length ∧
    ∃ z p, let dest := SourceOp.slotPtr storage b i
           SourceOp.Borrow e.domain (PushOp.lengthRAM z b lengths i dest xs.length) p xs ∧
           ∀ j, PushOp.SlotByte b lengths storage i j →
             a j = PushOp.copied z b lengths i dest p xs.length j

theorem BankMemory.pop
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (small : id < 64) (same : BankTouch e.v id a m) :
    BankMemory e id lengths storage b none a m := by
  refine ⟨same.control handler small, ?_, ?_, fun _ _ bad => nomatch bad⟩
  · exact fun j lo _ => same j (by unfold poolBase at lo; omega)
  exact fun j away _ => same j (by omega) (by unfold poolBase; omega)

theorem BankMemory.store
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (data : Cells e lengths storage st m) (found : st.banks[id]? = some bank)
    (decl : (residentBanks e.dir.banks)[id]? = some b)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank b first)
    (valid : i < b.capacity) (accepted : PushOp.Accepts lengths b xs.length)
    (safe : PushProtected e lengths i (SourceOp.slotPtr storage b i) xs.length b)
    (before : BankTouch e.v id z m)
    (input : SourceOp.Borrow e.domain
      (PushOp.lengthRAM z b lengths i (SourceOp.slotPtr storage b i) xs.length) p xs)
    (after : BankTouch e.v id a
      (PushOp.copied z b lengths i (SourceOp.slotPtr storage b i) p xs.length)) :
    BankMemory e id lengths storage b (some (i, xs)) a m := by
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose data.rows.limit
  refine ⟨(after.control handler small).append (safe.control.append (before.control handler small)),
    ?_, ?_, ?_⟩
  · intro j lo hi away
    unfold poolBase at lo hi
    exact (after j (by omega) away).trans
      ((PushOp.copied.keep (safe.stack j (by omega) (by omega))).trans (before j (by omega) away))
  · intro j away clear
    have outside := row.outside accepted.1 (clear i xs rfl)
    exact (after j (by omega) (by unfold poolBase; omega)).trans
      ((PushOp.copied.keep outside).trans (before j (by omega) (by unfold poolBase; omega)))
  intro idx payload changed
  cases changed
  refine ⟨valid, accepted, z, p, input, ?_⟩
  intro j byte
  have := (bankSlotOutside data handler.space handler.arena decl valid byte).1
  exact after j (by omega) (by unfold poolBase; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
