import PushBank
import PushCopy

/-! Compose the linked push for any valid bank. The saved registers
  are the only writes on failure. Success changes the payload and either
  the row count or the front index, depending on the old count. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM} {v w : Registers}
  {push fuel pc pool row lengths arena first i dest p len n : Nat}
  {id : Nat} {replace : Bool} {bank : ReleaseMachine.Bank} {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure Code (code : List Insn) (push : Nat) : Prop where
  select : Select code push
  width : WidthCode code push
  slot : SlotCode code push
  length : LengthCode code push
  copy : CopyCode code push
  commit : CommitCode code push

def copied (m : RAM) (b : ReleaseDirectory.Bank) (lengths i dest p len : Nat) :=
  Link.moveBytes (lengthRAM m b lengths i dest len) (SourceOp.payloadPtr b lengths dest) p len

def Outside (b : ReleaseDirectory.Bank) (lengths i dest len k : Nat) :=
  (fixedWidth lengths b = 1 ∨ k < header lengths i dest ∨ header lengths i dest+2 ≤ k) ∧
    (k < SourceOp.payloadPtr b lengths dest ∨ SourceOp.payloadPtr b lengths dest+len ≤ k)

theorem copied.keep {k : Nat} (away : Outside b lengths i dest len k) :
    copied m b lengths i dest p len k = m k := by
  unfold copied Link.moveBytes
  rw [if_neg (by have := away.2; omega)]
  exact lengthRAM.keep away.1

structure Target (domain : Nat → Prop) (v : Registers) (pool lengths i dest len : Nat)
    (b : ReleaseDirectory.Bank) : Prop where
  headerRoom : fixedWidth lengths b ≠ 1 → header lengths i dest + 2 < 2^64
  room : SourceOp.payloadPtr b lengths dest + len ≤ 2^64
  mapped : Mapped domain len (SourceOp.payloadPtr b lengths dest)
  stack : ∀ k, base v ≤ k → k < v 2 → Outside b lengths i dest len k
  row : ∀ k, pool ≤ k → k < pool+24 → Outside b lengths i dest len k

theorem Code.store (code : Code (loadLinked text 0) push)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (push+34) w m)
    (checked : Checked domain v w pc m pool row p xs.length bank.values.length lengths b)
    (memory : Pool domain m pool n) (addressEq : readLE m 8 (pool+1584) = arena)
    (data : Bank domain m row lengths arena bank b first) (away : v 2 ≤ row)
    (size : xs.length ≤ b.width) :
    let i := Deque.index first bank.values.length b.capacity
    let dest := SourceOp.slotPtr arena b i
    Target domain v row lengths i dest xs.length b →
    SourceOp.Borrow domain (lengthRAM m b lengths i dest xs.length) p xs →
    Link.ThroughMoves text domain (fun back =>
      Batch.CallResult text domain back v pc
        (commitRow (copied m b lengths i dest p xs.length) row first bank.values.length b.capacity) true) s := by
  intro i dest target value
  have small := Nat.lt_of_lt_of_le (Deque.index_lt data.row.cursor data.row.live) data.row.small
  have width : b.width < 1024 := Nat.mod_lt _ (by decide)
  obtain ⟨_, located, found⟩ := code.slot.find image hit checked memory addressEq data.row
  obtain ⟨_, _, payload, ready⟩ := code.length.putLength image found located small (by omega)
    target.headerRoom (fun k lo hi => (target.stack k lo hi).1)
  have after : Bank domain (copied m b lengths i dest p xs.length) row lengths arena bank b first :=
    data.keep fun k lo hi => copied.keep (target.row k lo hi)
  exact code.copy.run code.commit code.select.toLayout image ready payload value target.room
    target.mapped (fun k lo hi => (target.stack k lo hi).2) away
    after.row

abbrev Permitted (bank : ReleaseMachine.Bank) (xs : List UInt8) :=
  bank.values.length < bank.shape.capacity ∧ bank.shape.accepts xs = true

def written (v : Registers) (m : RAM) (pool lengths arena p : Nat) (xs : List UInt8)
    (bank : ReleaseMachine.Bank) (b : ReleaseDirectory.Bank) (first : Nat) :=
  let i := Deque.index first bank.values.length b.capacity
  let dest := SourceOp.slotPtr arena b i
  increment (copied (saved v m) b lengths i dest p xs.length) pool bank.values.length

abbrev Allowed (replace : Bool) (bank : ReleaseMachine.Bank) (xs : List UInt8) :=
  (replace = true ∨ bank.values.length < bank.shape.capacity) ∧ bank.shape.accepts xs = true

def committed (v : Registers) (m : RAM) (row lengths arena p : Nat) (xs : List UInt8)
    (bank : ReleaseMachine.Bank) (b : ReleaseDirectory.Bank) (first : Nat) :=
  let i := Deque.index first bank.values.length b.capacity
  let dest := SourceOp.slotPtr arena b i
  commitRow (copied (saved v m) b lengths i dest p xs.length) row first bank.values.length b.capacity

theorem Code.run (code : Code (loadLinked text 0) push)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel push v m)
    (args : Args v pc pool p xs.length id replace) (stack : Stack domain v pc)
    (memory : Pool domain m pool n) (live : id < n) (away : v 2 ≤ pool)
    (table : readLE m 8 (pool+1560) = lengths) (addressEq : readLE m 8 (pool+1584) = arena)
    (data : Bank domain m (pool+24 * id) lengths arena bank b first)
    (writable : Allowed replace bank xs →
      let i := Deque.index first bank.values.length b.capacity
      let dest := SourceOp.slotPtr arena b i
      Target domain v (pool+24 * id) lengths i dest xs.length b ∧
      SourceOp.Borrow domain (lengthRAM (saved v m) b lengths i dest xs.length) p xs) :
    if Allowed replace bank xs then
      Link.ThroughMoves text domain (fun back =>
        Batch.CallResult text domain back v pc
          (committed v m (pool+24 * id) lengths arena p xs bank b first) true) s
    else Batch.CallResult text domain s v pc (saved v m) false := by
  have same (k : Nat) (lo : pool ≤ k) : saved v m k = m k :=
    saved.keep stack.room (Or.inr (Nat.le_trans away lo))
  have fresh := data.keep (a := saved v m) (fun k lo _ => same k (by omega))
  have poolMem : Pool domain (saved v m) pool n :=
    ⟨memory.room, memory.mapped, (read_same _ _ (fun k lo _ => same k (by omega))).trans
      memory.count, memory.bound⟩
  have ready := code.select.available image hit args memory live stack fresh.row
  by_cases free : replace = true ∨ bank.values.length < b.capacity
  · rw [if_pos free] at ready
    obtain ⟨_, _, fields, atWidth⟩ := ready
    obtain ⟨_, _, checked, width, atCheck⟩ := code.width.mode image atWidth fields poolMem
      ((read_same _ _ (fun k lo _ => same k (by omega))).trans table) fresh.row
    have result := code.width.accepts code.select.toLayout image atCheck checked width
    have eq : Allowed replace bank xs ↔ Accepts lengths b xs.length := by
      rw [Allowed, data.capacity, and_iff_right free, data.accepts]
    split
    · rename_i pass
      rw [if_pos (eq.mp pass)] at result
      obtain ⟨_, active, out⟩ := result
      exact code.store image out active poolMem
        ((read_same _ _ (fun k lo _ => same k (by omega))).trans addressEq)
        fresh (by omega) (eq.mp pass).1 (writable pass).1 (writable pass).2
    rename_i fail
    rw [if_neg (fun h => fail (eq.mpr h))] at result
    exact result
  rw [if_neg free] at ready
  rw [if_neg (fun pass => free (data.capacity ▸ pass.1))]
  exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
