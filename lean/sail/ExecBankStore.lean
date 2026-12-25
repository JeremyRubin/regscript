import ExecBankStoreCopy

/-! The indexed slot writer never changes its descriptor. The
  caller selects the logical index and updates the ring counters. -/
namespace RegScript.RV64.SailProof.BankStore

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open PushOp

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM} {v w t : Registers}
  {start fuel pc pool row ptr len n first count arena lengths fwd i dest : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure Code (code : List Insn) (start : Nat) : Prop where
  layout : Layout code start
  width : WidthCode code start
  slot : SlotCode code start
  length : LengthCode code start
  copy : CopyCode code start

def written (v : Registers) (m : RAM) (lengths arena i ptr len : Nat)
    (b : ReleaseDirectory.Bank) :=
  copied (saved v m) b lengths i (SourceOp.slotPtr arena b i) ptr len

theorem Code.run {bank : ReleaseMachine.Bank}
    (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (stack : Stack domain v pc) (args : Args v pool row fwd ptr xs.length)
    (memory : Pool domain m pool n) (table : readLE m 8 (pool+1560) = lengths)
    (addressEq : readLE m 8 (pool+1584) = arena)
    (data : Bank domain m row lengths arena bank b first)
    (above : v 2 ≤ pool) (separate : v 2 ≤ row) (live : fwd < b.capacity) :
    let i := Deque.index first fwd b.capacity
    let dest := SourceOp.slotPtr arena b i
    (Accepts lengths b xs.length → Target domain v row lengths i dest xs.length b ∧
      SourceOp.Borrow domain (lengthRAM (saved v m) b lengths i dest xs.length) ptr xs) →
    if Accepts lengths b xs.length then
      Link.ThroughMoves text domain (fun back =>
        Batch.CallResult text domain back v pc (written v m lengths arena i ptr xs.length b) true) s
    else Batch.CallResult text domain s v pc (saved v m) false := by
  intro i dest safe
  have check := code.width.check code.layout image hit stack args memory table data.row
  split
  · rename_i accepts
    rw [if_pos accepts] at check
    obtain ⟨w, _, checked, ready⟩ := check
    have current : Pool domain (saved v m) pool n :=
      ⟨memory.room, memory.mapped,
        (read_same _ _ fun k lo _ => saved.keep stack.room (by omega)).trans memory.count,
        memory.bound⟩
    have area : readLE (saved v m) 8 (pool+1584) = arena :=
      (read_same _ _ fun k lo _ => saved.keep stack.room (by omega)).trans addressEq
    have rowData := data.keep (a := saved v m) fun k lo _ => saved.keep stack.room (by omega)
    obtain ⟨target, input⟩ := safe accepts
    have small := Nat.lt_of_lt_of_le (SourceOp.wrapped.small data.row.cursor live) data.row.small
    have width : b.width < 1024 := Nat.mod_lt _ (by decide)
    have := accepts.1
    obtain ⟨_, located, found⟩ := code.slot.find image ready checked current area rowData.row live
    obtain ⟨_, _, payload, call⟩ := code.length.putLength image found located small (by omega)
      target.headerRoom (fun k lo hi => (target.stack k lo hi).1)
    exact code.copy.run code.layout image call payload input target.room target.mapped
      (fun k lo hi => (target.stack k lo hi).2)
  rename_i bad
  rw [if_neg bad] at check
  exact check

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankStore
