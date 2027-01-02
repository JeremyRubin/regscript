import WalkSwitch

/-! Enter the packed handler or return to the caller after the common
  header and budget checks. Addresses in the table come from this link. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

structure Headers (text bytes : List Nat) (addr start : Nat) : Prop where
  image : Link.Image text
  push : Entry (loadLinked text 0) start
  cost : Debit (loadLinked text 0) start
  dispatch : Dispatch (loadLinked text 0) start
  pop : Link.Epilogue (loadLinked text 0) (start+170) 112 slots
  table : ∀ {domain : Nat → Prop} {m : RAM}, Link.Rodata domain addr bytes m →
    Table domain start m

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start d fuel addr : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {work : Work} {calls : UInt32}
  {b : UInt8} {bs : List UInt8}

theorem Frame.keep (frame : Frame domain v pc w m) (regs : Restores w t)
    (same : ∀ i, w 2+56 ≤ i → i < w 2+112 → a i = m i) :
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
  stack : 0x1bcd8 ≤ v 2-4016 ∨ v 2 ≤ 0x1bca0
  cursor : 0x1bcd8 ≤ v 12+16 ∨ v 12+24 ≤ 0x1bca0

theorem Caller.table (h : Caller domain v pc p len) (data : Table domain start m)
    (safe : Protected v) : Table domain start (consumed v len b bs m) := by
  intro i
  have := safe.stack
  have := safe.cursor
  exact h.jump (data i) (by unfold slot; omega) (by unfold slot; omega)

/-- Only a successful execution debit writes to the three meter words. -/
structure SeparateMeter (v : Registers) : Prop where
  stack : v 10+28 ≤ v 2-56 ∨ v 2 ≤ v 10+16
  table : v 10+28 ≤ 0x1bca0 ∨ 0x1bcd8 ≤ v 10+16

theorem Table.update (data : Table domain start m) (sep : SeparateMeter v) :
    Table domain start (Batch.update v m work calls) := by
  intro i
  refine ⟨(data i).mapped, (read_same _ _ ?_).trans (data i).value, (data i).positive⟩
  intro j lo high
  have := sep.table
  unfold slot at lo high
  exact Batch.update_outside _ _ _ _ _ (by omega)

theorem paid_kept (w : Registers) (work : Work) (calls : UInt32) :
    Restores w (paid w work calls) := by
  intro i _ quiet
  have ne : i ≠ 14 ∧ i ≠ 13 ∧ i ≠ 16 := by simp [volatile] at quiet; omega
  simp only [paid, charged, balance, put, ne, ↓reduceIte]

theorem prepared_kept (w : Registers) (b : UInt8) : FrameKept w (prepared w b) := by
  intro i _ quiet scratch
  have ne : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 13 ∧ i ≠ 16 := by simp [volatile] at quiet; omega
  unfold prepared
  split
  · exact if_neg ne.2.2.1
  split
  · simp only [tested, splitFamily, put, scratch, ne, ↓reduceIte]
  split <;> simp only [tested, splitFamily, bucket, put, scratch, ne, ↓reduceIte]

def DebitRegisters (w t : Registers) :=
  ∀ i, i ≠ 14 → i ≠ 13 → i ≠ 16 → t i = w i

theorem paid_regs (w : Registers) (work : Work) (calls : UInt32) :
    DebitRegisters w (paid w work calls) := by
  intro i x y z
  simp only [paid, charged, balance, put, x, y, z, ↓reduceIte]

theorem prepared_paid (regs : DebitRegisters w t) (hdr : w 15 = b.toNat) :
    Stable (prepared w b) (prepared t b) := by
  intro i ne _ same
  unfold prepared
  split
  · rename_i loop
    have other : i ≠ 16 := by
      intro eq
      apply same eq
      rw [prepared, if_pos loop, show put w 13 80 15 = w 15 from rfl, hdr, loop]
      rfl
    by_cases written : i = 13
    · rw [put, if_pos written, put, if_pos written]
    simp only [put, written, ↓reduceIte, regs i ne written other]
  have step : ∀ j, j ≠ 14 → tested rv t j = tested rv w j := by
    intro j diff
    have m := regs 11 (by decide) (by decide) (by decide)
    have b := regs 15 (by decide) (by decide) (by decide)
    by_cases dst : j = 13 ∨ j = 16
    · rcases dst with rfl | rfl <;> simp [tested, splitFamily, put, b]
    simp only [not_or] at dst
    simp only [tested, splitFamily, put, b, m, regs j diff dst.1 dst.2]
  split
  · exact step i ne
  have top := step 16 (by decide)
  have ptr := step 10 (by decide)
  split <;> simp only [bucket, put, top, ptr, step i ne]

def Routed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc : Nat)
    (v w : Registers) (m : RAM) (b : UInt8) (bs : List UInt8) :=
  if handler b = 170 then
    (∀ dir current loops, ReleaseControl.frame dir current loops b bs = some (.ordinary .success)) ∧
      ∃ cost t, Preserved v t ∧ t 10 = 2 ∧ Link.AtPC text domain s cost pc t m
  else
    ∃ cost t, Stable w t ∧ Frame domain v pc t m ∧
      Link.AtPC text domain s cost (start + handler b) t m

private theorem Headers.fromDispatch (code : Headers text bytes addr start)
    (hit : Link.AtPC text domain s fuel (start+60) t m)
    (frame : Frame domain v pc w m) (data : Table domain start m)
    (equal : Stable w (prepared t b)) (hdr : t 15 = b.toNat) :
    Routed text domain s start pc v w m b bs := by
  obtain ⟨cost, u, kept, status, after⟩ := code.dispatch.packed code.image hit hdr data
  have keep := equal.trans kept
  unfold Routed
  split
  · rename_i marked
    rw [marked] at after
    obtain ⟨z, abi, ret, done⟩ := frame.finish code.pop code.image after keep.restores
      (fun _ _ _ => rfl)
    exact ⟨fun dir cur loops => packed_frame dir cur loops bs marked,
      _, z, abi, ret.trans (status marked), done⟩
  exact ⟨cost, u, keep, frame.keep keep.restores (fun _ _ _ => rfl), after⟩

/-- Scan mode skips the debit, including the balance load. -/
theorem Headers.scanHeader (code : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (scan : v 11 ≠ 0) (rom : Link.Rodata domain addr bytes m) (safe : Protected v) :
    Routed text domain s start pc v (fetched v p len b bs) (consumed v len b bs m) b bs := by
  have begin_ := code.push.enter code.image entry ram h input
  have read := code.push.readHeader code.image begin_ h input
  have hit := code.push.mode code.image read
  rw [if_pos (show readRegs v p len b bs 11 ≠ 0 from scan)] at hit
  exact code.fromDispatch hit (h.frame (prepared_kept _ _)) (h.table (code.table rom) safe)
    (fun _ _ _ _ => rfl) rfl

def Executed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc : Nat)
    (v w : Registers) (m : RAM) (b : UInt8) (bs : List UInt8) (work : Work) (calls : UInt32) :=
  if work.remaining.toNat = 0 then
    debit 1 work = some (false, work) ∧
      ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s 30 pc t m
  else
    debit 1 work = some (true, Batch.unitCost work) ∧
      Routed text domain s start pc v w (Batch.update v m (Batch.unitCost work) (calls+1)) b bs

/-- With no balance the machine returns INVALID before it can inspect
the switch, even when the packed header would signal success. -/
theorem Headers.executeHeader (code : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (exec : v 11 = 0) (meter : Meter domain v (consumed v len b bs m) work calls)
    (funded : work.remaining.toNat ≠ 0 →
      Link.Rodata domain addr bytes m ∧ Protected v ∧ SeparateMeter v) :
    Executed text domain s start pc v (fetched v p len b bs)
      (consumed v len b bs m) b bs work calls := by
  have hit := code.cost.packed code.image code.push code.pop entry ram h input exec meter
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
  have frame : Frame domain v pc (fetched v p len b bs) (consumed v len b bs m) :=
    h.frame (prepared_kept _ _)
  have ready := frame.keep (Restores.refl _) (a := Batch.update v (consumed v len b bs m)
    (Batch.unitCost work) (calls+1)) (fun i lo hi =>
      Batch.update_outside _ _ _ _ _ (by have := sep.stack; have := frame.top; omega))
  exact ⟨hit.1, code.fromDispatch hit.2 ready (data.update sep)
    (prepared_paid (paid_regs _ _ _) rfl) rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
