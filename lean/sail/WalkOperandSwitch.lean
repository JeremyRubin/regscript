import WalkOrdinary

/-! The second packed jump table selects one of five specialized
  operand readers or the common base scanner. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def operandPC : Nat → Nat
  | 1 => 216
  | 3 => 467
  | 9 => 464
  | 10 => 473
  | 12 => 491
  | _ => 459

def operandSlot (i : Fin 12) := 0x1b0b0 + 4 * i.val

def OperandTable (domain : Nat → Prop) (start : Nat) (m : RAM) :=
  ∀ i : Fin 12, Mapped domain 4 (operandSlot i) ∧
    readLE m 4 (operandSlot i) = address (start + operandPC (i.val+1)) ∧
    address (start + operandPC (i.val+1)) < 2^31

def operandIndex (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 14) (2^64-1))) 11 (op.plus 0 11)

def operandTarget (op : Alu) (w : Registers) (dest : Nat) :=
  let delta := op.left (w 10) 2
  let addr := op.plus 0x1b000 0xb0
  let t := put (put (put w 10 delta) 11 0x1b000) 11 addr
  put (put t 10 (op.plus addr delta)) 10 (op.signed 32 dest)

structure OperandSwitch (text bytes : List Nat) (addr start : Nat) : Prop where
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+206) w =
    if w 11 = 0 then .tail (address (start+350)) w else .tail (address (start+207)) w
  guard : ∀ op w, runSegment (loadLinked text 0) op 3 (start+207) w =
    let t := operandIndex op w
    if t 11 < t 10 then .tail (address (start+459)) t else .tail (address (start+210)) t
  jump : ∀ op w, runSegment (loadLinked text 0) op 6 (start+210) w =
    .read 4 (op.plus (op.plus (op.plus 0x1b000 0xb0) (op.left (w 10) 2)) 0) fun dest =>
      let t := operandTarget op w dest
      dispatch (loadLinked text 0).length (jalrTarget (t 10) 0) t
        (runSegment (loadLinked text 0) op 0)
  table : ∀ {domain : Nat → Prop} {m : RAM},
    Link.Rodata domain addr bytes m → OperandTable domain start m

variable {domain : Nat → Prop} {v w : Registers} {pc p len start d fuel addr : Nat}
  {m : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {b : UInt8}

theorem OperandTable.of_rodata (rom : Link.Rodata domain 0x1b078 bytes m)
    (within : 104 ≤ bytes.length)
    (words : ∀ i : Fin 12, readLE (Link.dataBytes bytes) 4 (56 + 4 * i.val) =
      address (start + operandPC (i.val+1)) ∧ address (start + operandPC (i.val+1)) < 2^31) :
    OperandTable domain start m := by
  intro i
  obtain ⟨mapped, value⟩ := rom.load (offset := 56 + 4 * i.val) (n := 4) (by omega)
  rw [← Nat.add_assoc] at mapped value
  exact ⟨mapped, value.trans (words i).1, (words i).2⟩

private theorem OperandSwitch.indirect (code : OperandSwitch text bytes addr start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+210) w m)
    {i : Fin 12} (index : w 10 = i.val) (table : OperandTable domain start m) :
    Link.AtPC text domain s (fuel+6) (start + operandPC (i.val+1))
      (operandTarget rv w (address (start + operandPC (i.val+1)))) m := by
  obtain ⟨mapped, value, positive⟩ := table i
  have slot : ∀ j : Fin 12,
      rv.plus (rv.plus (rv.plus 0x1b000 0xb0) (rv.left j.val 2)) 0 = operandSlot j := by
    decide +kernel
  apply hit.then_segment image (by decide)
  rw [code.jump, index, slot]
  refine Link.Reaches.load mapped value ?_
  have go : operandTarget rv w (address (start + operandPC (i.val+1))) 10 =
      address (start + operandPC (i.val+1)) := if_pos positive
  dsimp only
  rw [go, target_aligned (by omega) (by unfold address origin; omega), dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

def OperandAt (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start n : Nat) (m : RAM) :=
  ∃ cost t, Frame domain v pc t m ∧ t 12 = v 12 ∧ t 14 = n ∧
    Link.AtPC text domain s cost (start + operandPC n) t m

theorem OperandSwitch.run (code : OperandSwitch text bytes addr start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+206) w m)
    (frame : Frame domain v pc w m) (scan : w 11 ≠ 0) (rd : w 12 = v 12)
    (small : w 14 < 16) (table : OperandTable domain start m) :
    OperandAt text domain s v pc start (w 14) m := by
  have mode := code.mode w
  rw [if_neg (fun eq => scan eq)] at mode
  have check := hit.then_tail image (by decide) mode
  have branch := code.guard rv w
  have next : Frame domain v pc (operandIndex rv w) m :=
    (frame.write 10 _ (by decide)).write 11 _ (by decide)
  have values (op : Alu) : operandIndex op w 11 = op.plus 0 11 ∧
      operandIndex op w 10 = op.plus (w 14) (2^64-1) := ⟨rfl,rfl⟩
  dsimp only at branch
  rw [(values rv).1, show rv.plus 0 11 = 11 by rfl] at branch
  by_cases out : 11 < operandIndex rv w 10
  · rw [if_pos out] at branch
    have fallback : operandPC (w 14) = 459 := by
      rw [(values rv).2] at out
      exact (show ∀ j : Fin 16, 11 < rv.plus j.val (2^64-1) → operandPC j.val = 459
        by decide +kernel) ⟨_, small⟩ out
    refine ⟨fuel+1+3, _, next, rd, rfl, ?_⟩
    rw [fallback]
    exact check.then_tail image (by decide) branch
  rw [if_neg out] at branch
  let i : Fin 12 := ⟨operandIndex rv w 10, by omega⟩
  have eq : w 14 = i.val+1 := by
    change w 14 = operandIndex rv w 10 + 1
    rw [(values rv).2] at out ⊢
    change ¬ 11 < (w 14 + (2^64-1)) % 2^64 at out
    change w 14 = (w 14 + (2^64-1)) % 2^64 + 1
    omega
  have jump := code.indirect image (check.then_tail image (by decide) branch) (i := i) rfl table
  refine ⟨fuel+1+3+6, operandTarget rv (operandIndex rv w) (address (start + operandPC (i.val+1))),
    ?_, rd, rfl, ?_⟩
  · unfold operandTarget
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact next
  rw [show operandPC (w 14) = operandPC (i.val+1) from congrArg operandPC eq]
  exact jump

theorem Constants.protectedTable (rom : Constants domain v addr bytes m) : Protected v := by
  have := rom.stack
  have := rom.cursor
  have := rom.covers
  constructor <;> omega

theorem OperandSwitch.scan (code : OperandSwitch text bytes addr start)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (base_ : handler b = 206) :
    OperandAt text domain s v pc start (b.toNat / 16) (consumed v len b bs m) := by
  have pending : Pending d b :=
    ⟨fun eq => False.elim (pool eq), fun _ => by rw [base_]; decide⟩
  have branch := headers.scan entry ram h input bound field pointer scan pending
    (fun _ => ⟨rom.toRodata, rom.protectedTable⟩)
  have other : b ≠ 0x50 := fun eq =>
    (by decide : handler 0x50 ≠ 206) ((congrArg handler eq.symm).trans base_)
  rw [offset, if_neg (not_or.mpr ⟨pool,other⟩), base_] at branch
  obtain ⟨cost, w, keep, frame, hit⟩ := branch
  have mode : w 11 = v 11 := keep 11 (by decide) (by decide) (by decide) (by decide)
  have rd : w 12 = v 12 := keep 12 (by decide) (by decide) (by decide) (by decide)
  have upper : w 14 = b.toNat / 16 :=
    (keep 14 (by decide) (by decide) (by decide) (by decide)).trans (Nat.shiftRight_eq_div_pow _ 4)
  have table := code.table (rom.keep (h.consumedOutside (b := b) (bs := bs))).toRodata
  have result := code.run headers.image hit frame (by rw [mode]; exact scan) rd
    (by have := b.toNat_lt; omega) table
  rw [upper] at result
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
