import WalkSwitch

/-! Enter the packed handler or return to the caller after the common
  header and budget checks. Addresses in the table come from this link. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

structure Packed (text bytes : List Nat) (addr start : Nat) : Prop where
  image : Link.Image text
  push : Entry (loadLinked text 0) start
  cost : Debit (loadLinked text 0) start
  dispatch : Dispatch (loadLinked text 0) start
  pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots
  table : ∀ {domain : Nat → Prop} {m : RAM}, Link.Rodata domain addr bytes m →
    Table domain start m

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start d fuel addr : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {work : Work} {calls : UInt32}
  {b : UInt8} {bs : List UInt8}

theorem Frame.keep (frame : Frame domain v pc w m) (regs : Restores w t)
    (same : ∀ i, w 2+40 ≤ i → i < w 2+80 → a i = m i) :
    Frame domain v pc t a := by
  have sp := regs 2 (by decide) rfl
  refine ⟨by rw [sp, frame.top], frame.room, frame.link, ?_, by rw [sp]; exact frame.mapped, ?_⟩
  · intro i quiet other free
    exact (regs i (by rintro rfl; exact free (by decide)) quiet).trans
      (frame.fixed i quiet other free)
  intro x mem
  rw [sp]
  refine (read_same _ _ ?_).trans (frame.saved x mem)
  have := spills x mem
  exact fun i lo hi => same i (by omega) (by omega)

structure Protected (v : Registers) : Prop where
  stack : 0x1b0b0 ≤ v 2-256 ∨ v 2 ≤ 0x1b078
  cursor : 0x1b0b0 ≤ v 12+16 ∨ v 12+24 ≤ 0x1b078

theorem Caller.table (h : Caller domain v pc p len) (data : Table domain start m)
    (safe : Protected v) : Table domain start (consumed v len b bs m) := by
  intro i
  have := safe.stack
  have := safe.cursor
  exact h.jump (data i) (by unfold slot; omega) (by unfold slot; omega)

/-- Only a successful execution debit writes to the three meter words. -/
structure SeparateMeter (v : Registers) : Prop where
  stack : v 10+28 ≤ v 2-40 ∨ v 2 ≤ v 10+16
  table : v 10+28 ≤ 0x1b078 ∨ 0x1b0b0 ≤ v 10+16

theorem Table.update (data : Table domain start m) (sep : SeparateMeter v) :
    Table domain start (Batch.update v m work calls) := by
  intro i
  refine ⟨(data i).mapped, (read_same _ _ ?_).trans (data i).value, (data i).positive⟩
  intro j lo high
  have := sep.table
  unfold slot at lo high
  exact Batch.update_outside _ _ _ _ _ (by omega)

theorem paid_scratch (w : Registers) (work : Work) (calls : UInt32) :
    Scratch w (paid w work calls) := by
  intro i x y z
  simp only [paid, charged, balance, put, x, y, z, ↓reduceIte]

theorem Frame.update (frame : Frame domain v pc w m) (sep : SeparateMeter v) :
    Frame domain v pc (paid w work calls) (Batch.update v m (Batch.unitCost work) (calls+1)) := by
  have := frame.top
  have := sep.stack
  exact frame.keep (paid_scratch _ _ _).restores fun _ _ _ =>
    Batch.update_outside _ _ _ _ _ (by omega)

def Routed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc : Nat)
    (v w : Registers) (m : RAM) (b : UInt8) (bs : List UInt8) :=
  if handler b = 161 then
    (∀ dir current loops, ReleaseControl.frame dir current loops b bs = some (.ordinary .success)) ∧
      ∃ cost t, Preserved v t ∧ t 10 = 2 ∧ Link.AtPC text domain s cost pc t m
  else
    ∃ cost t, Stable w t ∧ Frame domain v pc t m ∧
      Link.AtPC text domain s cost (start + handler b) t m

private theorem Packed.fromDispatch (code : Packed text bytes addr start)
    (hit : Link.AtPC text domain s fuel (start+63) t m)
    (frame : Frame domain v pc t m) (data : Table domain start m)
    (equal : Scratch w t) (pool : w 7 ≠ 0) (hdr : w 15 = b.toNat) (upper : w 14 = hi b) :
    Routed text domain s start pc v w m b bs := by
  obtain ⟨cost, u, keep, status, after⟩ := code.dispatch.packed (b := b) code.image hit
    (by rw [equal 7 (by decide) (by decide) (by decide)]; exact pool)
    ((equal 15 (by decide) (by decide) (by decide)).trans hdr)
    ((equal 14 (by decide) (by decide) (by decide)).trans upper) data
  unfold Routed
  split
  · rename_i marked
    rw [marked] at after
    obtain ⟨z, abi, ret, done⟩ := frame.finish code.pop code.image after keep.restores
      (fun _ _ _ => rfl)
    exact ⟨fun dir cur loops => packed_frame dir cur loops bs marked,
      _, z, abi, ret.trans (status marked), done⟩
  have first : Stable w t := fun i _ => equal i
  exact ⟨cost, u, first.trans keep, frame.keep keep.restores (fun _ _ _ => rfl), after⟩

/-- Scan mode skips the debit, including the balance load. -/
theorem Packed.scan (code : Packed text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (scan : v 11 ≠ 0) (rom : Link.Rodata domain addr bytes m) (safe : Protected v) :
    Routed text domain s start pc v (fetched v p len d b bs) (consumed v len b bs m) b bs := by
  have begin_ := code.push.enter code.image entry ram h input
  have read := code.push.readHeader code.image begin_ h input bound field pointer
  rw [if_neg pool] at read
  have hit := code.push.mode code.image read
  rw [if_pos (show fetched v p len d b bs 11 ≠ 0 from scan)] at hit
  exact code.fromDispatch hit (h.frame (Restores.refl _)) (h.table (code.table rom) safe)
    (fun _ _ _ _ => rfl) pool rfl rfl

def Executed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc : Nat)
    (v w : Registers) (m : RAM) (b : UInt8) (bs : List UInt8) (work : Work) (calls : UInt32) :=
  if work.remaining.toNat = 0 then
    debit 1 work = some (false, work) ∧
      ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s 29 pc t m
  else
    debit 1 work = some (true, Batch.unitCost work) ∧
      Routed text domain s start pc v w (Batch.update v m (Batch.unitCost work) (calls+1)) b bs

/-- With no balance the machine returns INVALID before it can inspect
the switch, even when the packed header would signal success. -/
theorem Packed.execute (code : Packed text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (exec : v 11 = 0) (meter : Meter domain v (consumed v len b bs m) work calls)
    (funded : work.remaining.toNat ≠ 0 →
      Link.Rodata domain addr bytes m ∧ Protected v ∧ SeparateMeter v) :
    Executed text domain s start pc v (fetched v p len d b bs)
      (consumed v len b bs m) b bs work calls := by
  have hit := code.cost.packed code.image code.push code.pop entry ram h input bound field
    pointer pool exec meter
  unfold Charged at hit
  unfold Executed
  split
  · rename_i zero
    rw [if_pos zero] at hit
    exact hit
  rename_i nz
  rw [if_neg nz] at hit
  obtain ⟨rom, safe, sep⟩ := funded nz
  have data := h.table (b := b) (bs := bs) (code.table rom) safe
  have frame : Frame domain v pc (fetched v p len d b bs) (consumed v len b bs m) :=
    h.frame (Restores.refl _)
  exact ⟨hit.1, code.fromDispatch hit.2 (frame.update sep) (data.update sep)
    (paid_scratch _ _ _) pool rfl rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
