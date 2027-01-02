import WalkExecAllLoadPathCopy

/-! The callback scratch descriptor and the selected front and count
  fields are disjoint from the payload. The byte copy preserves the
  service table, caller stack, registers, and all other banks. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.LoadPath

variable {p : Extensions.TxGet.AuthenticatedPath} {ptr id : Nat} {d : ReleaseDirectory.Bank}

theorem BankMemory.path
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (cells : Cells e lengths storage st m)
    (small : id < 64) (lengthEq : lengths = 0)
    (valid : shape d) (room : d.offset+4096 ≤ storageBytes e.dir)
    (source : SourceOp.Borrow e.domain m ptr p.siblings.flatten)
    (high : ExtensionOp.base t+4016 = e.v 2)
    (same : ∀ j, scratch t j → z j =
      replace (Link.moveBytes m (storage+d.offset) ptr p.siblings.flatten.length)
        (poolBase e.v+24 * id) (p.siblings.flatten.length/32) j) :
    BankMemory e id lengths storage d (.path p) z m ∧ WalkSpills e.v z m ∧
    readLE z 4 (poolBase e.v+24 * id+8) = 0 ∧
    readLE z 4 (poolBase e.v+24 * id+12) = p.siblings.length := by
  subst lengths
  let copied := Link.moveBytes m (storage+d.offset) ptr p.siblings.flatten.length
  have touch (j : Nat) (area : scratch t j)
      (field : j < poolBase e.v+24 * id+8 ∨ poolBase e.v+24 * id+16 ≤ j) :
      z j = copied j := by
    rw [same j area, replace, store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
  have depth := p.depth
  obtain ⟨size, fit⟩ := Extensions.TapPath.copy_bound p
  have low : e.v 2-writerDepth ≤ ExtensionOp.base t := by
    have := handler.space.room
    unfold ExtensionOp.base at high ⊢
    omega
  have stack := cells.backing.stack
  have changed : BankTouch e.v id z copied :=
    fun j area => touch j (by unfold scratch; omega)
  have alone : PushWrites e (e.v 2) z copied := changed.control handler small
  have stable (j : Nat) (outside : j < storage ∨ storage+storageBytes e.dir ≤ j) : copied j = m j :=
    if_neg (by omega)
  have control : PushWrites e (e.v 2) z m := by
    refine ⟨alone.top, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun j lo hi field => (alone.stack j lo hi field).trans (stable j (by omega))
    · have := cells.backing.machine
      exact fun j lo hi => (alone.machine j lo hi).trans (stable j (by omega))
    · have := cells.backing.wire
      exact fun j lo hi => (alone.wire j lo hi).trans (stable j (by omega))
    · have := cells.backing.rom
      exact fun j lo hi => (alone.rom j lo hi).trans (stable j (by omega))
    · have := cells.backing.workspace
      exact fun j region => (alone.regs j region).trans (stable j (by omega))
    intro j area outside
    exact (alone.caller j area outside).trans (stable j (by rw [cells.backing.address]; exact outside))
  refine ⟨⟨control, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j lo hi other
    unfold poolBase at lo hi
    exact (changed j (by omega) other).trans (stable j (by omega))
  · intro j area clear
    exact (changed j (by omega) (by unfold poolBase; omega)).trans (siblingOutside valid clear)
  · intro i xs live
    obtain ⟨inside, accepted, a, q, borrow, atSlot⟩ := installSiblings
      (storage := storage) valid source live
    refine ⟨inside, accepted, a, q, borrow, ?_⟩
    intro j hit
    have away : j < e.v 2-execStackDepth ∨ e.v 2+22576 ≤ j := by
      have := (List.getElem?_eq_some_iff.mp (show p.siblings[i]? = some xs from live)).choose
      simp only [PushOp.SlotByte, ne_eq, not_true_eq_false, false_and, or_false,
        SourceOp.slotPtr, valid.2.1] at hit
      omega
    exact (changed j (by omega) (by unfold poolBase; omega)).trans (atSlot j hit)
  · intro j area
    exact (touch j (by unfold scratch; omega) (by unfold poolBase; omega)).trans
      (stable j (by omega))
  · exact (read_same _ _ fun j lo hi =>
      (same j (by unfold scratch; unfold poolBase at lo; omega)).trans
        (store_outside _ _ _ _ _ (by omega))).trans (read_store _ _ _ _ (by decide))
  refine (read_same _ _ fun j lo hi =>
    same j (by unfold scratch; unfold poolBase at lo; omega)).trans ?_
  rw [replace, size, Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  exact read_store _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
