import BatchDebit
import BatchRestore

/-! After selecting a valid routine, execution takes exactly one of
three paths. CLOBBER goes straight to the arity load, BATCH debits a
unit, and RESTORE saves the complement of the return mask. -/
namespace RegScript.RV64.SailProof.Batch

open CSource CSource.Charge BatchId

noncomputable section

structure Execute (code : List Insn) (l : Site) : Prop where
  ids : Layout code l
  pop : Pop code l
  scan : Scan code l
  charge : Debit code l
  restore : Restore code l

/-- Only the selected mode needs its fields. The arity byte must
survive the writes that precede its load. -/
structure Bookkeeping (domain : Nat → Prop) (v : Registers) (m : RAM)
    (d ptr : Nat) (work : Work) (calls : UInt32) (mask : Nat) : Prop where
  batch : v 12 = 0x5d → Receipt domain v m work calls
  charged : v 12 = 0x5d → work.remaining.toNat ≠ 0 →
    ptr+27 ≤ v 10+16 ∨ v 10+28 ≤ ptr+26
  restore : v 12 = 0x5e → Returns domain v m d ptr mask
  saved : v 12 = 0x5e → ptr+27 ≤ d+1872 ∨ d+1874 ≤ ptr+26

def Executed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (pc d fuel : Nat) (a : RAM) (ptr : Nat) (n : UInt8)
    (work : Work) (calls : UInt32) (mask : Nat) : Prop :=
  if v 12 = 0x5d then
    if work.remaining.toNat = 0 then
      debit 1 work = some (false, work) ∧
      ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s (fuel+19) pc t a
    else
      debit 1 work = some (true, unitCost work) ∧
      Arguments text domain s l v pc d (fuel+11) (update v a (unitCost work) (calls+1)) ptr n
  else if v 12 = 0x5e then
    Arguments text domain s l v pc d (fuel+5) (preserve d a mask) ptr n
  else
    Arguments text domain s l v pc d (fuel+1) a ptr n

variable {domain : Nat → Prop} {v w : Registers} {pc d table fuel mask : Nat}
  {text : List Nat} {s : Cpu} {l : Site} {m a : RAM}
  {id n : UInt8} {work : Work} {calls : UInt32}

theorem Execute.indexed (layout : Execute (loadLinked text 0) l) (image : Link.Image text)
    {p : Nat} (state : Active domain v pc d w a) (whereAt : w 26 = p)
    (start : Link.AtPC text domain s fuel (if w 27 = 0 then l.start+29 else l.start+18) w a)
    (exec : v 13 = 0) (stack : Mapped domain 176 (base v))
    (field : Field domain v 1 (p+26)) (value : readLE a 1 (p+26) = n.toNat)
    (book : Bookkeeping domain v m d p work calls mask)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Executed text domain s l v pc d fuel a p n work calls mask := by
  have flags := state.executing exec
  unfold Executed
  split
  · rename_i batch
    rw [if_neg (fun flag => flags.charge.mp flag batch)] at start
    have paid := layout.charge.run image layout.ids layout.pop start state
      ((book.batch batch).keep same)
    unfold Debited at paid
    split
    · rename_i zero
      rw [if_pos zero] at paid
      exact paid
    · rename_i nz
      rw [if_neg nz] at paid
      obtain ⟨fee, u, ptr, live, hit⟩ := paid
      refine ⟨fee, layout.scan.readArity image hit live (ptr.trans whereAt) field ?_⟩
      have := book.charged batch nz
      exact (read_same _ _ fun i lo hi => update_outside _ _ _ _ i (by omega)).trans value
  · rename_i free
    rw [if_pos (flags.charge.mpr free)] at start
    split
    · rename_i restore
      have next : runSegment (loadLinked text 0) rv 1 (l.start+29) w =
          .tail (address (l.start+30)) w := by
        rw [layout.scan.bypass, if_neg (fun no => no (flags.restore.mpr restore))]
      obtain ⟨u, ptr, live, hit⟩ := layout.restore.run image
        (start.then_tail image (by decide) next) state whereAt stack ((book.restore restore).keep same)
      apply layout.scan.readArity image hit live ptr field
      unfold preserve
      rw [Verifier.read_disjoint _ _ _ _ _ _ (book.saved restore), value]
    · rename_i plain
      have next : runSegment (loadLinked text 0) rv 1 (l.start+29) w =
          .tail (address (l.start+34)) w := by
        rw [layout.scan.bypass, if_pos (mt flags.restore.mp plain)]
      exact layout.scan.readArity image (start.then_tail image (by decide) next) state
        whereAt field value

/-- Start at rs_batch_visit itself. Keep the post-ID RAM explicit so
the next proof can recover the operand reader even on a charged call. -/
theorem FromEntry.execute (run : FromEntry text l) (image : Link.Image text)
    (layout : Execute (loadLinked text 0) l)
    {memory arities tail : ReleaseBatch.Bytes} {r : Reader} {p : Nat} {more : Bool}
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p arities.length more)
    (exec : v 13 = 0) (wire : r.unread memory = id :: tail)
    (ordinary : (more && id == 255) = false) (arity : arities[id.toNat]? = some n)
    (fields : Arity domain v m d table id n)
    (book : Bookkeeping domain v m d (table + 32 * id.toNat) work calls mask) :
    (∀ cursors, ReleaseBatch.record arities cursors (r.unread memory) = do
      let (args, rest) ← ReleaseBatch.readArgs cursors n.toNat tail
      return (⟨id.toNat, args⟩, rest)) ∧
    ∃ after, Executed text domain s l v pc d (guardSteps v+68) after
        (table + 32 * id.toNat) n work calls mask ∧
      readLE after 8 (v 11+16) = r.pos+1 ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → after i = m i := by
  obtain ⟨record, after, ⟨t, live, location, indexed⟩, pos, same⟩ :=
    run.index image layout.scan entry ram h sep arg wire ordinary arity fields
  exact ⟨record, after, layout.indexed image live location indexed exec h.stack fields.field
    ((fields.field.read same).trans fields.value) book same, pos, same⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
