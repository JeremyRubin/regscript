import WalkPreflightMemory
import WalkCallPreflight

/-! Recover the bank bindings and routine descriptors at each call
  site from one directory. Only a routine loads the earlier-body
  offsets. A main-program RESTORE checks the zero call count. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan

variable {domain : Nat → Prop} {v w t : Registers} {pc p len pos start d addr table origin : Nat}
  {m a z : RAM} {wire bs : List UInt8} {fs : List Saved} {b : UInt8}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
  {size ptr value : Nat}

structure Contents (domain : Nat → Prop) (v : Registers) (m : RAM) (d p : Nat)
    (dir : ReleaseControl.Directory) (current : Option Nat) : Prop where
  nonnull : d ≠ 0
  pool : Cell domain v m 8 (v 10+352) d
  count : Cell domain v m 4 (d+1552) dir.cursorBanks.length
  small : dir.cursorBanks.length ≤ 255
  bank : ∀ i (inside : i < dir.cursorBanks.length),
    Cell domain v m 1 (d + i + 1592) dir.cursorBanks[i].toNat
  routines : (ReleaseControl.arities dir).length ≤ dir.routines.length
  returns : (ReleaseControl.arities dir).length ≤ dir.returns.length
  total : Cell domain v m 4 (d+1544) (ReleaseControl.arities dir).length
  limited : (ReleaseControl.arities dir).length ≤ 255
  calls : current = none → Cell domain v m 4 (d+1848) 0
  lookup : ∃ table origin,
    (∀ pos, current = some pos → p = origin + pos) ∧
    ∀ (id arity : UInt8), (ReleaseControl.arities dir)[id.toNat]? = some arity →
      Cell domain v m 8 (d+1576) table ∧
      Cell domain v m 1 (table + 32 * id.toNat+26) arity.toNat ∧
      (current ≠ none → ∃ offset, dir.starts.2[id.toNat]? = some offset ∧
        Cell domain v m 8 (table + 32 * id.toNat) (origin + offset))
structure Directory (domain : Nat → Prop) (v : Registers) (m : RAM) (d p : Nat)
    (dir : ReleaseControl.Directory) (current : Option Nat) : Prop extends Contents domain v m d p dir current where
  defining : readLE m 1 (v 12+468) = 0 ↔ current = none

theorem Directory.bindings (data : Directory domain v m d p dir current)
    (args : Args v w) (same : ScanChanges v a m) :
    Bank.Bindings domain w a d dir.cursorBanks := by
  refine ⟨?_, data.count.bank args same, data.small, fun i h => (data.bank i h).bank args same⟩
  rw [args.machine]
  exact data.pool.bank args same

private theorem Cell.nestedField (c : Cell domain v m size ptr value)
    (args : Args v w) (sp : t 2 = base w) (rd : t 11 = w 12) : Batch.Field domain t size ptr :=
  (c.bank args (a := m) (fun _ _ _ _ => rfl)).field sp rd

private theorem Cell.guard (c : Cell domain v m size ptr value)
    (args : Args v w) (sp : t 2 = base w) (rd : t 11 = w 12) :
    Batch.GuardField domain t size ptr :=
  let f := c.nestedField args sp rd
  ⟨f.fits, f.mapped, f.stack⟩

private theorem flagField (mem : Memory domain v p addr bytes wire m)
    (args : Args v w) (sp : t 2 = base w) (rd : t 11 = w 12) :
    Batch.Field domain t 1 (t 11+468) := by
  have := mem.state.room
  have := mem.apart
  have bottom : Batch.base t = w 2-256 :=
    (congrArg (fun x => x-176) sp).trans (Nat.sub_sub (w 2) 80 176)
  rw [rd, args.state]
  refine ⟨by omega, mem.state.field (by decide), ?_, by rw [rd, args.state]; omega⟩
  rw [bottom, sp, base, args.sp]
  omega

private theorem Directory.nested (data : Directory domain v m d p dir current)
    (mem : Memory domain v p addr bytes wire m) (same : ScanChanges v a m)
    (args : Args v w) (sp : t 2 = base w) (rd : t 11 = w 12) :
    Batch.GuardReads domain t a d ∧
    (current = none → Batch.callCount a d = 0) ∧
    ∃ table origin, Batch.Loaded domain t a d p table origin dir current := by
  have := mem.apart
  have flag := flagField mem args sp rd
  have defining : Batch.inDefinition t a = 0 ↔ current = none := by
    rw [Batch.inDefinition, rd, args.state,
      read_same (other := m) _ _ (fun i lo hi => same i (by omega) (by omega) (by omega))]
    exact data.defining
  obtain ⟨table, origin, here, lookup⟩ := data.lookup
  refine ⟨⟨⟨flag.fits, flag.mapped, flag.stack⟩,
    fun zero => (data.calls (defining.mp zero)).guard args sp rd⟩,
    fun main => ((data.calls main).bank args same).value, table, origin,
    data.routines, data.returns, ⟨data.total.nestedField args sp rd, data.limited,
      (data.total.bank args same).value⟩, defining, here, ?_⟩
  intro id arity found
  obtain ⟨pointer, field, placed⟩ := lookup id arity found
  refine ⟨⟨pointer.nestedField args sp rd, (pointer.bank args same).value,
      field.nestedField args sp rd, (field.bank args same).value⟩, ⟨flag, ?_⟩, ?_⟩
  · intro inDef
    obtain ⟨_, _, body⟩ := placed (mt defining.mpr inDef)
    exact body.nestedField args sp rd
  intro defined
  obtain ⟨offset, ok, body⟩ := placed defined
  exact ⟨offset, ok, (body.bank args same).value⟩

theorem Directory.call (data : Directory domain v m d p dir current)
    (mem : Memory domain v p addr bytes wire m) (same : ScanChanges v a m)
    (args : Args v w) (h : Caller domain w pc p len) :
    CallData domain w a start p len d b bs dir current := by
  have after := (args.changes (ScanChanges.consumed (b := b) (bs := bs) (m := a) h)).trans same
  obtain ⟨guards, count, loaded⟩ := data.nested mem after args
    (t := WalkBatch.nested start w p len d b bs) nested_sp h.args.2
  exact ⟨fun _ => ⟨guards, count⟩, loaded⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
