import WalkOrdinary

/-! The second jump table has fourteen entries. The first entry is
  unreachable in scan mode because SHA256STREAM takes the extension
  path before this switch. Specialized readers and the common
  base scanner cover every remaining operand. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def operandPC : Nat → Nat
  | 1 => 225
  | 3 => 513
  | 4 => 534
  | 7 => 536
  | 9 => 546
  | 10 => 487
  | 12 => 519
  | 14 => 524
  | _ => 482

def operandSlot (i : Fin 14) := 0x1bcd8 + 4 * i.val

def OperandTable (domain : Nat → Prop) (start : Nat) (m : RAM) :=
  ∀ i : Fin 14, Mapped domain 4 (operandSlot i) ∧
    readLE m 4 (operandSlot i) = address (start + operandPC (i.val+1)) ∧
    address (start + operandPC (i.val+1)) < 2^31

def operandIndex (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 16) (2^64-1))) 11 (op.plus 0 13)

def operandTarget (op : Alu) (w : Registers) (dest : Nat) :=
  let delta := op.left (w 10) 2
  let addr := op.plus 0x1c000 (2^64-808)
  let t := put (put (put w 10 delta) 11 0x1c000) 11 addr
  put (put t 10 (op.plus addr delta)) 10 (op.signed 32 dest)

structure OperandSwitch (text bytes : List Nat) (addr start : Nat) : Prop where
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+215) w =
    if w 8 = 0 then .tail (address (start+268)) w else .tail (address (start+216)) w
  guard : ∀ op w, runSegment (loadLinked text 0) op 3 (start+216) w =
    let t := operandIndex op w
    if t 11 < t 10 then .tail (address (start+482)) t else .tail (address (start+219)) t
  jump : ∀ op w, runSegment (loadLinked text 0) op 6 (start+219) w =
    .read 4 (op.plus (op.plus (op.plus 0x1c000 (2^64-808)) (op.left (w 10) 2)) 0) fun dest =>
      let t := operandTarget op w dest
      dispatch (loadLinked text 0).length (jalrTarget (t 10) 0) t
        (runSegment (loadLinked text 0) op 0)
  table : ∀ {domain : Nat → Prop} {m : RAM},
    Link.Rodata domain addr bytes m → OperandTable domain start m

variable {domain : Nat → Prop} {v w : Registers} {pc p len start d fuel addr : Nat}
  {m : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {b : UInt8}

theorem OperandTable.of_rodata (rom : Link.Rodata domain 0x1bca0 bytes m)
    (within : 112 ≤ bytes.length)
    (words : ∀ i : Fin 14, readLE (Link.dataBytes bytes) 4 (56 + 4 * i.val) =
      address (start + operandPC (i.val+1)) ∧ address (start + operandPC (i.val+1)) < 2^31) :
    OperandTable domain start m := by
  intro i
  obtain ⟨mapped, value⟩ := rom.load (offset := 56 + 4 * i.val) (n := 4) (by omega)
  rw [← Nat.add_assoc] at mapped value
  exact ⟨mapped, value.trans (words i).1, (words i).2⟩

private theorem OperandSwitch.indirect (code : OperandSwitch text bytes addr start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+219) w m)
    {i : Fin 14} (index : w 10 = i.val) (table : OperandTable domain start m) :
    Link.AtPC text domain s (fuel+6) (start + operandPC (i.val+1))
      (operandTarget rv w (address (start + operandPC (i.val+1)))) m := by
  obtain ⟨mapped, value, positive⟩ := table i
  have slot : ∀ j : Fin 14,
      rv.plus (rv.plus (rv.plus 0x1c000 (2^64-808)) (rv.left j.val 2)) 0 = operandSlot j := by
    decide +kernel
  apply hit.then_segment image (by decide)
  rw [code.jump, index, slot]
  refine Link.Reaches.load mapped value ?_
  have go : operandTarget rv w (address (start + operandPC (i.val+1))) 10 =
      address (start + operandPC (i.val+1)) := if_pos positive
  dsimp only
  rw [go, target_aligned (by omega) (by unfold address origin; omega), dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

def PeekRegs (w : Registers) (p pos len : Nat) :=
  w 5 = p ∧ w 6 = pos ∧ w 7 = len

def OperandAt (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start n p pos len : Nat) (m : RAM) :=
  ∃ cost t, Frame domain v pc t m ∧ t 12 = v 12 ∧ t 16 = n ∧ PeekRegs t p pos len ∧
    Link.AtPC text domain s cost (start + operandPC n) t m

theorem OperandSwitch.run (code : OperandSwitch text bytes addr start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+215) w m)
    (frame : Frame domain v pc w m) (scan : w 8 ≠ 0) (rd : w 12 = v 12)
    (small : w 16 < 16) (table : OperandTable domain start m) :
    OperandAt text domain s v pc start (w 16) (w 5) (w 6) (w 7) m := by
  have mode := code.mode w
  rw [if_neg (fun eq => scan eq)] at mode
  have check := hit.then_tail image (by decide) mode
  have branch := code.guard rv w
  have next : Frame domain v pc (operandIndex rv w) m :=
    (frame.write 10 _ (by decide)).write 11 _ (by decide)
  have values (op : Alu) : operandIndex op w 11 = op.plus 0 13 ∧
      operandIndex op w 10 = op.plus (w 16) (2^64-1) := ⟨rfl,rfl⟩
  dsimp only at branch
  rw [(values rv).1, show rv.plus 0 13 = 13 by rfl] at branch
  by_cases out : 13 < operandIndex rv w 10
  · rw [if_pos out] at branch
    have fallback : operandPC (w 16) = 482 := by
      rw [(values rv).2] at out
      exact (show ∀ j : Fin 16, 13 < rv.plus j.val (2^64-1) → operandPC j.val = 482
        by decide +kernel) ⟨_, small⟩ out
    refine ⟨fuel+1+3, _, next, rd, rfl, ⟨rfl,rfl,rfl⟩, ?_⟩
    rw [fallback]
    exact check.then_tail image (by decide) branch
  rw [if_neg out] at branch
  let i : Fin 14 := ⟨operandIndex rv w 10, by omega⟩
  have eq : w 16 = i.val+1 := by
    change w 16 = operandIndex rv w 10 + 1
    rw [(values rv).2] at out ⊢
    change ¬ 13 < (w 16 + (2^64-1)) % 2^64 at out
    change w 16 = (w 16 + (2^64-1)) % 2^64 + 1
    omega
  have jump := code.indirect image (check.then_tail image (by decide) branch) (i := i) rfl table
  refine ⟨fuel+1+3+6, operandTarget rv (operandIndex rv w) (address (start + operandPC (i.val+1))),
    ?_, rd, rfl, ⟨rfl,rfl,rfl⟩, ?_⟩
  · unfold operandTarget
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact next
  rw [show operandPC (w 16) = operandPC (i.val+1) from congrArg operandPC eq]
  exact jump

theorem Constants.protectedTable (rom : Constants domain v addr bytes m) : Protected v := by
  have := rom.stack
  have := rom.cursor
  have := rom.covers
  constructor <;> omega

theorem Stable.extensionFields {bs : List UInt8} {b : UInt8}
    (keep : Stable (fetched v p len b bs) w) (h : Caller domain v pc p len)
    (ext : extended b) :
    w 8 = v 11 ∧ w 12 = v 12 ∧ w 16 = b.toNat / 16 ∧ w 13 = lo b ∧
      w 10 = v 10 ∧ w 15 = b.toNat := by
  have loop : b ≠ 0x50 := by rintro rfl; exact (by decide : ¬ extended 0x50) ext
  unfold fetched prepared at keep
  rw [if_neg loop, if_pos ext] at keep
  refine ⟨?_, keep 12 (by decide) (by omega) (by omega), ?_,
    keep 13 (by decide) (by omega) (by omega), keep 10 (by decide) (by omega) (by omega),
    keep 15 (by decide) (by omega) (by omega)⟩
  · rw [keep 8 (by decide) (by omega) (by omega)]
    exact Nat.mod_eq_of_lt (h.fits 11)
  · rw [keep 16 (by decide) (by omega) (fun _ eq => loop (UInt8.toNat_inj.mp eq))]
    exact Nat.shiftRight_eq_div_pow _ 4

theorem Stable.fields {bs : List UInt8} {b : UInt8}
    (keep : Stable (fetched v p len b bs) w) (h : Caller domain v pc p len)
    (loop : b ≠ 0x50) (ordinary : ¬ extended b) :
    w 8 = v 11 ∧ w 12 = v 12 ∧ w 16 = b.toNat / 16 ∧ w 13 = lo b ∧
      w 19 = v 10 ∧ w 15 = b.toNat := by
  unfold fetched prepared at keep
  rw [if_neg loop, if_neg ordinary] at keep
  split at keep
  · refine ⟨?_, keep 12 (by decide) (by omega) (by omega), ?_,
      keep 13 (by decide) (by omega) (by omega), ?_,
      keep 15 (by decide) (by omega) (by omega)⟩
    · rw [keep 8 (by decide) (by omega) (by omega)]
      exact Nat.mod_eq_of_lt (h.fits 11)
    · rw [keep 16 (by decide) (by omega) (fun _ eq => loop (UInt8.toNat_inj.mp eq))]
      exact Nat.shiftRight_eq_div_pow _ 4
    rw [keep 19 (by decide) (by omega) (by omega)]
    exact Nat.mod_eq_of_lt (h.fits 10)
  · refine ⟨?_, keep 12 (by decide) (by omega) (by omega), ?_,
      keep 13 (by decide) (by omega) (by omega), ?_,
      keep 15 (by decide) (by omega) (by omega)⟩
    · rw [keep 8 (by decide) (by omega) (by omega)]
      exact Nat.mod_eq_of_lt (h.fits 11)
    · rw [keep 16 (by decide) (by omega) (fun _ eq => loop (UInt8.toNat_inj.mp eq))]
      exact Nat.shiftRight_eq_div_pow _ 4
    rw [keep 19 (by decide) (by omega) (by omega)]
    exact Nat.mod_eq_of_lt (h.fits 10)

theorem OperandSwitch.scan (code : OperandSwitch text bytes addr start)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (base_ : handler b = 215) :
    OperandAt text domain s v pc start (b.toNat / 16) p (len-bs.length) len
      (consumed v len b bs m) := by
  have pending : Pending b := by unfold Pending; rw [base_]; decide
  have branch := headers.scan entry ram h input scan pending ⟨rom.toRodata, rom.protectedTable⟩
  rw [base_] at branch
  obtain ⟨cost, w, keep, frame, hit⟩ := branch
  have loop : b ≠ 0x50 := fun eq => by subst b; contradiction
  have other : ¬ extended b := by
    intro ext
    rw [handler, if_neg loop, if_pos ext] at base_
    contradiction
  have fields := keep.fields h loop other
  have mode := fields.1
  have rd := fields.2.1
  have upper := fields.2.2.1
  have table := code.table (rom.keep (h.consumedOutside (b := b) (bs := bs))).toRodata
  have result := code.run headers.image hit frame (by rw [mode]; exact scan) rd
    (by have := b.toNat_lt; omega) table
  have peek : PeekRegs w p (len-bs.length) len := by
    have eq : len-bs.length = len-(b::bs).length+1 := by
      have := input.remaining
      simp only [List.length_cons] at *
      omega
    unfold PeekRegs
    rw [keep 5 (by decide) (by omega) (by omega),
      keep 6 (by decide) (by omega) (by omega),
      keep 7 (by decide) (by omega) (by omega), eq]
    unfold fetched prepared
    rw [if_neg loop, if_neg other]
    split <;> exact ⟨rfl,rfl,rfl⟩
  rw [upper, peek.1, peek.2.1, peek.2.2] at result
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
