import ExecPolicySchnorrAccess
import WalkExecAllState
import WalkExecEffectMemory
import WalkExecReservedRun

/-! The verifier table and descriptor are caller data. Operand reads can
  overwrite spills, the instruction cursor and the fee counters. The
  machine's table pointer and curve record lie outside those updates. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open ReleaseBatch ReleaseControl Verifier

/-- Only the opaque user pointer and the two callback slots have to
    survive workspace and bank writes. -/
structure ServiceTable (e : Main) (svc : Link.Services) (a : RAM) (table : Nat) : Prop where
  room : table+72 ≤ 2^64
  mapped : Mapped e.domain 72 table
  user : readLE a 8 table = svc.user
  domain : readLE a 8 (table+56) = address svc.domainPC
  schnorr : readLE a 8 (table+64) = address svc.schnorrPC
  domainExternal : (loadLinked e.text 0).length ≤ svc.domainPC
  schnorrExternal : (loadLinked e.text 0).length ≤ svc.schnorrPC
  safe : ∀ i, (table ≤ i ∧ i < table+8 ∨ table+56 ≤ i ∧ i < table+72) →
    CallerByte e.v e.workspace e.width i ∧
      (i < bankBase e.workspace e.width e.owner ∨
        bankBase e.workspace e.width e.owner+storageBytes e.dir ≤ i)

/-- A named curve has no borrowed bytes. An explicit descriptor may
    occupy any subrange of the original program. -/
def DescriptorSafe (e : Main) (a : RAM) :=
  ∀ i, readLE a 8 (e.v 10+336) ≤ i →
    i < readLE a 8 (e.v 10+336)+readLE a 8 (e.v 10+344) →
    CallerByte e.v e.workspace e.width i ∧
      (i < bankBase e.workspace e.width e.owner ∨
        bankBase e.workspace e.width e.owner+storageBytes e.dir ≤ i)

structure ServiceView (e : Main) (svc : Link.Services) (st : State) (a : RAM) : Prop where
  table : ∃ table, readLE a 8 (e.v 10+8) = table ∧ ServiceTable e svc a table
  curve : Link.Curve e.domain a (e.v 10+328) st.curve
  fields : DescriptorSafe e a

variable {e : Main} {svc : Link.Services} {st : State} {t : Registers}
  {a m z : RAM} {table : Nat}

theorem ServiceTable.current (h : ServiceTable e svc a table)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) a m) :
    ServiceTable e svc m table := by
  refine ⟨h.room, h.mapped, (read_same _ _ ?_).trans h.user,
    (read_same _ _ ?_).trans h.domain, (read_same _ _ ?_).trans h.schnorr,
    h.domainExternal, h.schnorrExternal, h.safe⟩
  all_goals
    intro i lo hi
    obtain ⟨live, away⟩ := h.safe i (by omega)
    exact kept i live away

private theorem ServiceTable.apart (h : ServiceTable e svc a table) :
    (table+72 ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ table) ∧
    (table+72 ≤ e.v 10 ∨ e.v 10+360 ≤ table) := by
  have low := (h.safe table (by omega)).1
  have high := (h.safe (table+71) (by omega)).1
  exact ⟨by have := low.stack; have := high.stack; omega,
    by have := low.machine; have := high.machine; omega⟩

theorem DescriptorSafe.program {slots storage : Nat}
    (separate : AwayFromWorkspace e.workspace slots e.width (e.caller 11) e.program.length)
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length e.addr
      e.bytes.length e.workspace e.width storage)
    (stack : e.caller 11+e.program.length ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.caller 11)
    (apart : e.caller 11+e.program.length ≤ e.v 10 ∨ e.v 10+360 ≤ e.caller 11)
    (inside : readLE a 8 (e.v 10+344) ≠ 0 →
      e.caller 11 ≤ readLE a 8 (e.v 10+336) ∧
      readLE a 8 (e.v 10+336)+readLE a 8 (e.v 10+344) ≤ e.caller 11+e.program.length) :
    DescriptorSafe e a := by
  intro i lo hi
  have := inside (by omega)
  have bank := backing.wire
  rw [backing.address] at bank
  unfold AwayFromWorkspace workspaceSize at separate
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

theorem ServiceView.read (view : ServiceView e svc st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (changed : ReadStep e.v m a) :
    ServiceView e svc st m := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have record : ∀ i, e.v 10+328 ≤ i → i < e.v 10+352 → m i = a i :=
    fun i lo hi => changed i (by omega) (by omega) (by omega)
  obtain ⟨table, ptr, slots⟩ := view.table
  refine ⟨⟨table, (read_same _ _ (fun i lo hi => changed i (by omega) (by omega)
    (by omega))).trans ptr, slots.current ?_⟩, view.curve.keep record ?_, ?_⟩
  · intro i byte _
    have := byte.stack
    have := byte.machine
    exact changed i (by omega) (by omega) (by omega)
  · intro i lo hi
    have live := (view.fields i lo hi).1
    have := live.stack
    have := live.machine
    exact changed i (by omega) (by omega) (by omega)
  have pointer : readLE m 8 (e.v 10+336) = readLE a 8 (e.v 10+336) :=
    read_same _ _ (fun i lo hi => record i (by omega) (by omega))
  have size : readLE m 8 (e.v 10+344) = readLE a 8 (e.v 10+344) :=
    read_same _ _ (fun i lo hi => record i (by omega) (by omega))
  unfold DescriptorSafe
  rw [pointer, size]
  exact view.fields

theorem ServiceView.access (view : ServiceView e svc st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (changed : ReadStep e.v m a)
    (machine : t 10 = e.v 10) (sp : t 2+80 = e.v 2) :
    ∃ table, PolicyOp.Schnorr.Access e.text e.domain svc t m st.curve table := by
  have current := view.read entry changed
  obtain ⟨table, ptr, slots⟩ := current.table
  have := slots.apart.2
  refine ⟨table, by rw [machine]; exact ptr, slots.room, slots.mapped, by omega,
    slots.user, slots.schnorr, slots.schnorrExternal, by rw [machine]; exact current.curve, ?_⟩
  rw [machine]
  intro i lo hi
  have live := (current.fields i lo hi).1
  have := live.stack
  have := live.machine
  unfold PolicyOp.base
  omega

theorem ServiceView.domain (view : ServiceView e svc st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (before : BeforeArgs e.v z a) (read : PolicyRead e.v m z)
    (machine : t 10 = e.v 10) (sp : t 2+80 = e.v 2) (reader : t 11 = e.v 2+10088) :
    ∃ table, readLE m 8 (t 10+8) = table ∧ table+56 < 2^64 ∧
      Mapped e.domain 8 table ∧ Mapped e.domain 8 (table+56) ∧
      readLE m 8 table = svc.user ∧ readLE m 8 (table+56) = address svc.domainPC ∧
      (loadLinked e.text 0).length ≤ svc.domainPC ∧
      (table+64 ≤ PolicyOp.base t ∨ t 11+24 ≤ table) ∧
      (table+64 ≤ t 10 ∨ t 10+360 ≤ table) := by
  have changed : ReadStep e.v m a := fun i area pos fee =>
    (read i (by omega) pos).trans (before i (by omega) pos fee)
  obtain ⟨table, ptr, slots⟩ := (view.read entry changed).table
  have := slots.room
  obtain ⟨stack, away⟩ := slots.apart
  exact ⟨table, by rw [machine]; exact ptr, by omega,
    fun i lo hi => slots.mapped i lo (by omega),
    fun i lo hi => slots.mapped i (by omega) (by omega),
    slots.user, slots.domain, slots.domainExternal, by unfold PolicyOp.base; omega, by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
