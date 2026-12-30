import SourceReturn

/-! Select the register read, a small literal or the remaining
  selector tests. Selector 15 is a gap between the first two groups. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {dest : Nat}

structure Fields (v w : Registers) (sel : UInt8) : Prop where
  saved : Preserved v w
  machine : w 10 = v 10
  selector : w 11 = sel.toNat
  dest : w 13 = v 12

def Selected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (m : RAM) (sel : UInt8) (dest : Nat) :=
  ∃ fuel w, Fields v w sel ∧ Link.AtPC text domain s fuel dest w m

theorem Fields.put12 (f : Fields v w sel) (x : Nat) : Fields v (put w 12 x) sel :=
  ⟨f.saved.trans (.put_reg _ _ _ rfl), f.machine, f.selector, f.dest⟩

theorem Fields.put14 (f : Fields v w sel) (x : Nat) : Fields v (put w 14 x) sel :=
  ⟨f.saved.trans (.put_reg _ _ _ rfl), f.machine, f.selector, f.dest⟩

def firstBlock (sel : UInt8) : Nat :=
  if sel.toNat < 15 then 3
  else if 16 ≤ sel.toNat ∧ sel.toNat < 32 then 25 else 33

theorem Code.first (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel source v m) (abi : Args v pc sel) :
    Selected text domain s v m sel (source+firstBlock sel) := by
  have := abi.room
  let w := headRegs rv v
  have fields : Fields v w sel :=
    ⟨(Preserved.put_reg _ 13 _ rfl).trans (.put_reg _ 12 _ rfl), rfl, abi.selector,
      show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (by omega)⟩
  have head := code.head rv v
  dsimp only at head
  rw [abi.selector, show headRegs rv v 12 = 14 from rfl] at head
  unfold firstBlock
  split
  · rw [if_neg (by omega)] at head
    exact ⟨_, _, fields, hit.then_tail image (by decide) head⟩
  rw [if_pos (by omega)] at head
  have after := hit.then_tail image (by decide) head
  have gap := code.gap w
  rw [fields.selector] at gap
  by_cases missing : sel.toNat = 15
  · rw [if_neg (by omega)]
    rw [if_pos missing] at gap
    exact ⟨_, _, fields.put12 _, after.then_tail image (by decide) gap⟩
  rw [if_neg missing] at gap
  have next := after.then_tail image (by decide) gap
  have limit := code.limit (put w 12 15)
  rw [(fields.put12 _).selector] at limit
  split
  · rw [if_neg (by omega)] at limit
    exact ⟨_, _, (fields.put12 _).put12 _, next.then_tail image (by decide) limit⟩
  rw [if_pos (by omega)] at limit
  exact ⟨_, _, (fields.put12 _).put12 _, next.then_tail image (by decide) limit⟩

theorem Code.small (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Selected text domain s v m sel (source+25)) (abi : Args v pc sel)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32) :
    Back text domain s v pc 1 (output v (0x199f4+(sel.toNat-16)) 1 m) := by
  obtain ⟨_, w, f, entry⟩ := hit
  have saved : Preserved v (literalRegs rv w) := by
    unfold literalRegs
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact f.saved
  refine code.oneByte image (entry.then_tail image (by decide) (code.literal rv w))
    abi saved f.dest ?_ rfl
  have pointer (op : Alu) : literalRegs op w 11 =
      op.plus (op.plus (op.plus 0x1a000 (2^64-1548)) (w 11)) (2^64-16) := rfl
  rw [pointer, f.selector, show rv.plus 0x1a000 (2^64-1548) = 0x199f4 from rfl]
  exact (show ∀ i : Fin 32, 16 ≤ i.val →
    rv.plus (rv.plus 0x199f4 i.val) (2^64-16) = 0x199f4+(i.val-16)
      by decide +kernel) ⟨_,hi⟩ lo

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
