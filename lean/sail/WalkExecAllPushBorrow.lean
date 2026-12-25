import WalkExecAllPushProtected
import WalkExecAllPushRows

/-! The MOVE operand remains readable between entering deque_push
  and its copy. Spills lie below the policy frame. A length write
  is separate from a direct source or a still-live bank slot. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl SourceOp

variable {e : Main} {lengths storage first policy push ptr i dest : Nat}
  {bank : ReleaseMachine.Bank} {b : ReleaseDirectory.Bank} {st : State}
  {s : Cpu} {a m : RAM} {w t u : Registers} {xs : Bytes}

theorem SourcePointer.saved (pointer : SourcePointer e a lengths storage st xs ptr)
    (hit : MoveAtPush e.text e.domain s e.v w t u e.caller e.pc e.site e.owner e.start policy push
      m ptr xs)
    (stack : PushOp.Stack e.domain u (policy+843)) :
    Borrow e.domain (PushOp.saved u m) ptr xs := by
  apply hit.value.keep
  intro k lo hi
  have := pointer.outside (by omega)
  have := hit.stack
  have sp := hit.inner.sp
  unfold PolicyOp.base at sp
  exact PushOp.saved.keep stack.room (by unfold PushOp.base; omega)

private theorem PushProtected.direct
    (safe : PushProtected e lengths i dest xs.length b)
    (address : e.addr = 0x1b078) (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (source : DirectPointer e.v e.workspace e.width ptr xs)
    (k : Nat) (lo : ptr ≤ k) (hi : k < ptr+xs.length) :
    PushOp.Outside b lengths i dest xs.length k := by
  rcases source with regs | ordinal | constants
  · exact safe.regs k (.inr (.inr (by omega)))
  · exact safe.machine k (by omega) (by omega)
  exact safe.rom k (by omega) (by omega)

/-- A previous selector remains clear of the length header of any
    writable slot in the original arena, even after a segment pop. -/
theorem SourcePointer.pushHeader {oldLengths oldStorage k : Nat} {next : State}
    (pointer : SourcePointer e a oldLengths oldStorage st xs ptr)
    (old : Cells e oldLengths oldStorage st a) (current : Cells e lengths storage next m)
    (address : e.addr = 0x1b078) (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (decl : (residentBanks e.dir.banks)[0]? = some b) (valid : i < b.capacity)
    (safe : PushProtected e lengths i (slotPtr storage b i) xs.length b)
    (lo : ptr ≤ k) (hi : k < ptr+xs.length) :
    PushOp.fixedWidth lengths b = 1 ∨ k < PushOp.header lengths i (slotPtr storage b i) ∨
      PushOp.header lengths i (slotPtr storage b i)+2 ≤ k := by
  rcases pointer.source with direct | stored
  · exact (safe.direct address rom direct k lo hi).1
  have table := old.rows.table.trans current.rows.table.symm
  have arena := old.backing.address.trans current.backing.address.symm
  subst oldLengths oldStorage
  have pos : 0 < st.banks.length := Nat.pos_of_ne_zero old.rows.nonempty
  let head := st.banks[0]
  have present : st.banks[0]? = some head := List.getElem?_eq_getElem pos
  obtain ⟨desc, start, data, declared⟩ := old.rows.row 0 head present
  have descEq := Option.some.inj (declared.symm.trans decl)
  subst desc
  have apart := stored.apart present data valid old.fits (old.rows.other decl)
  dsimp only at apart
  omega

theorem SourcePointer.pushBorrow (pointer : SourcePointer e a lengths storage st xs ptr)
    (hit : MoveAtPush e.text e.domain s e.v w t u e.caller e.pc e.site e.owner e.start policy push
      m ptr xs)
    (stack : PushOp.Stack e.domain u (policy+843))
    (rows : PushRows e.domain e.v a e.workspace lengths storage e.dir st.banks)
    (head : st.banks[0]? = some bank)
    (decl : (residentBanks e.dir.banks)[0]? = some b)
    (data : PushOp.Bank e.domain a (poolBase e.v) lengths storage bank b first)
    (address : e.addr = 0x1b078) (rom : 0x1b3cc ≤ 0x1b078+e.bytes.length)
    (permitted : PushOp.Permitted bank xs) :
    let i := Deque.index first bank.values.length b.capacity
    let dest := slotPtr storage b i
    PushProtected e lengths i dest xs.length b →
    Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) b lengths i dest xs.length) ptr xs := by
  intro i dest safe
  apply (pointer.saved hit stack).keep
  intro k lo hi
  apply PushOp.lengthRAM.keep
  rcases pointer.source with direct | stored
  · exact (safe.direct address rom direct k lo hi).1
  have free := permitted.1
  rw [data.capacity] at free
  have apart := stored.apartSorted head data free permitted.2 rows.solo (rows.sorted decl)
  change PushOp.fixedWidth lengths b = 1 ∨ ptr+xs.length ≤ PushOp.header lengths i dest ∨
    PushOp.header lengths i dest+2 ≤ ptr at apart
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
