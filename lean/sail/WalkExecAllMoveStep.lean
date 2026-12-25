import WalkExecAllCells
import WalkExecAllMoveBankStore

/-! Lift a resident MOVE through the paid instruction boundary. Each
  successful copy supplies the updated register bytes at the next cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge

variable {e : Main} {lengths storage slots pos cursor : Nat} {st : State}
  {k : Scope} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {b sel : UInt8} {rest xs : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : BatchId.Site} {policy take reader byte operand source writer cell : Nat}

theorem Scope.readByte {dir : ReleaseControl.Directory} {program : Bytes}
    (head : (k.reader dir pos (b::rest)).rest program = b::rest) :
    (k.reader dir pos (b::rest)).afterId program = k.reader dir (pos+1) rest ∧
      (k.reader dir (pos+1) rest).rest program = rest := by
  have eq : (k.reader dir pos (b::rest)).afterId program = k.reader dir (pos+1) rest := by
    rw [Suspended.afterId, head]
    simp [Scope.reader]
    omega
  exact ⟨eq, by rw [← eq]; exact Suspended.rest_after head⟩

theorem Scope.readArgs {dir : ReleaseControl.Directory} {program args : Bytes}
    (h : (k.reader dir pos (args ++ rest)).rest program = args ++ rest) :
    (k.reader dir (pos+args.length) rest).rest program = rest := by
  induction args generalizing pos with
  | nil => exact h
  | cons b args ih =>
    have next := ih (pos := pos+1) (Scope.readByte h).2
    rw [List.length_cons, show pos+(args.length+1) = pos+1+args.length by omega]
    exact next

theorem Metadata.store {d : VM.Domain} {c : CSource.Sighash.Cache} (old : Metadata e a d c)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : StoreWrites e.v e.workspace e.width z a) : Metadata e z d c := by
  have gap := arena.safe.2
  unfold workspaceSize at gap
  have := space.cells
  have := entry.top
  have := entry.high
  have := entry.machine
  refine old.keep ?_ ?_ (old.active.keep ?_ (CallerBytes.store (fun _ _ _ => rfl) writes))
    (old.cache.keep ?_)
  all_goals intros i <;> intros <;>
    exact writes i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Boundary.store {j cost : Nat} {wire : Bytes} {back : Cpu} {file : Register → Bytes}
    (before : Boundary e k pos wire st s a work calls cursor)
    (values : invariant e (Cells e lengths storage) k pos wire st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writes : StoreWrites e.v e.workspace e.width z a) (paid : cost ≤ st.remaining)
    (walk : AtRange e.text e.domain back e.v e.caller e.pc e.site e.start e.owner e.program
      e.dir.routines.length e.addr e.bytes (k.reader e.dir j rest) [] k.saved k.ids z
        (bodyCost work cost) (calls+1))
    (head : (k.reader e.dir j rest).rest e.program = rest)
    (regs : CallRegisters e.v z e.workspace e.width file) (idle : Inactive e.v z k.ids) :
    e.live (invariant e (Cells e lengths storage)) k j rest
      {chargedState st cost 1 with registers := file} back := by
  have counters := before.words.charged (ticks := 1) before.bound before.balance.symm paid
    before.walk.1.2.budget walk.1.2.budget (fun _ lo hi => writes.machine arena entry lo (by omega))
  have stream := before.stream.keep (a := z) fun _ lo hi =>
    writes.machine arena entry (by omega) (by omega)
  exact ⟨z, _, _, cursor, ⟨walk, before.root, Nat.le_trans (Nat.sub_le _ _) before.bound,
    head, idle, stream, before.remaining, counters.registers file, before.kept.store writes,
    before.metadata.store entry space arena writes⟩,
    values.1, values.2.stored entry space arena writes regs rfl rfl values.2.clean⟩

theorem Cells.residentValue (data : Cells e lengths storage st a)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (ord : Option Nat) (other : ¬(64 ≤ sel.toNat ∧ sel.toNat < 128))
    (hit : SourceOp.value st.registers st.banks ord sel = some xs) :
    (xs.length ≤ e.width → AssignValue e.width st.registers ord sel xs) ∧
    ((32 ≤ sel.toNat → sel.toNat < 48 → RestrictedC.zeroLength sel.toNat ≤ e.width) →
      xs.length ≤ e.width) := by
  have bound := data.sourceBound arena ord sel xs hit
  unfold SourceOp.value at hit
  by_cases src : sel.toNat < 15
  · rw [dif_pos src] at hit
    cases hit
    exact ⟨fun _ => .register src rfl bound, fun _ => data.resident _⟩
  rw [dif_neg src, if_neg other] at hit
  unfold SourceOp.immediateValue at hit
  split at hit
  · rename_i literal
    cases hit
    exact ⟨fun _ => .literal literal.1 literal.2, fun _ => arena.widthBound.1⟩
  split at hit
  · rename_i zero
    cases hit
    rw [List.length_replicate]
    exact ⟨fun fits => .zero zero.1 zero.2 fits, fun fits => fits zero.1 zero.2⟩
  split at hit
  · obtain ⟨_, active, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨fun _ => .ordinal (by assumption) active, fun _ => arena.widthBound.1⟩
  contradiction

variable (address : e.addr = 0x1b078)
  (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
  (move : MoveCode e.text e.start byte policy)
  (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
  (access : SourceOp.AccessCode (loadLinked e.text 0) source)
  (entry : DequeCaller e.domain e.v e.caller e.pc)
  (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
  (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
  (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
  (endPtr : e.workspace+(4080+15*e.width) < 2^64)
  (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
    e.addr e.bytes.length)
  (copy : CopyEffects effects)

include address code move linked access entry space arena gap endPtr apart copy

theorem Paid.moveValue
    (h : Paid e (invariant e (Cells e lengths storage)) k pos b (0x15::sel::rest)
      st s a z work calls cursor w)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (hit : SourceOp.value st.registers st.banks k.ids.head? sel = some xs)
    (fits : xs.length ≤ e.width) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (effects.ordinary k.ids pos b [0x15,sel] (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+2) rest) := by
  have data := h.data.2
  have step := h.op
  rw [address] at step code apart
  have read : ReadStep e.v z a := fun i sp loc fee => h.writes i (by omega) loc fee
  have old := data.regs.afterControl arena entry (depth := writerDepth) (by omega) read.range
  have clear := read.range.store.preserve entry space data.clear
  have ordinary : ordinarySlot e.v z (b.toNat % 16) := by simp [ordinarySlot, clear]
  have idle := read.inactive entry h.before.idle
  let cur := (k.reader e.dir pos (b::0x15::sel::rest)).afterId e.program
  have run :
      if (Batch.unitCost work).remaining.toNat < VM.units xs.length then
        FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner
      else Link.ThroughMoves e.text e.domain (fun back => ∃ m,
        StoreWrites e.v e.workspace e.width m z ∧
        AtRange e.text e.domain back e.v e.caller e.pc e.site e.start e.owner e.program
          e.dir.routines.length 0x1b078 e.bytes ((cur.afterId e.program).afterId e.program)
          [] k.saved k.ids m (bodyCost (Batch.unitCost work) (VM.units xs.length)) (calls+1) ∧
        CallRegisters e.v m e.workspace e.width (copyFile st.registers b xs) ∧
        Inactive e.v m k.ids) s := by
    by_cases bank : 64 ≤ sel.toNat ∧ sel.toNat < 128
    · have view : MoveBanks e.domain e.v z e.workspace e.width lengths storage st.banks :=
        fun later => data.banks (later.trans read.range.store)
      rw [SourceOp.value, dif_neg (by omega), if_pos bank] at hit
      exact step.bankStore code move linked access entry space arena gap apart (by simp)
        old idle family dst ordinary view bank.1 bank.2 fits hit h.frames
        (Suspended.rest_after h.before.head)
    have value := (data.residentValue arena _ bank hit).1 fits
    exact step.store code move linked access.registers endPtr entry space arena gap apart
      (by simp) old idle family dst ordinary clear value h.frames (Suspended.rest_after h.before.head)
  unfold cur at run
  rw [copy k.ids pos b sel (some xs) (dispatchState st) family dst hit
    (fun ys found => data.sourceBound arena _ _ ys (hit.trans found)) data.clean,
    Option.bind_some, meteredCost]
  have balance := dispatchState.balance h.before.balance.symm h.funded
  rw [← balance] at run
  split
  · rename_i enough
    rw [if_neg (Nat.not_lt.mpr enough)] at run
    have paid : 1+VM.units xs.length ≤ st.remaining := by
      change VM.units xs.length ≤ st.remaining-1 at enough
      have := h.funded
      have := h.before.balance
      omega
    have charge : bodyCost (Batch.unitCost work) (VM.units xs.length) =
        bodyCost work (1+VM.units xs.length) := bodyCost.add work 1 _
    obtain ⟨first, afterId⟩ := Scope.readByte h.before.head
    obtain ⟨kind, afterKind⟩ := Scope.readByte afterId
    obtain ⟨last, tail⟩ := Scope.readByte afterKind
    rw [charge, first, kind, last, ← address] at run
    apply Link.ThroughMemory.map run.memory
    rintro back ⟨m, writes, walk, regs, idle⟩
    have live := h.before.store h.data entry space arena (writes.trans read.range.store)
      paid walk tail regs idle
    simpa only [dispatchState, chargedState, Nat.sub_sub] using live
  rename_i short
  rw [if_pos (Nat.lt_of_not_ge short)] at run
  exact Link.ThroughMemory.done (h.before.reject (run.prepend read.range))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
