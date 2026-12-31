import ExecBaseFrame
import Link.Rodata

/-! Execute the range check and read the actual signed jump-table
  word in rs_base_op. The three hash-family opcodes share one target.
  The four unused table slots select the zero-result epilogue. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {pc start fuel : Nat} {i : Fin 15}

def offset : Nat → Nat
  | 0 => 168         -- READ
  | 1 | 7 | 14 => 21 -- HASH, PATH, CHAIN
  | 3 => 185         -- SLICE
  | 4 => 200         -- JOIN_BITS
  | 6 => 106         -- JOIN
  | 9 => 245         -- DIGITS
  | 10 => 35         -- REDUCE
  | 12 => 298        -- VERIFY_EQUAL
  | 13 => 126        -- SIGHASH
  | _ => 688

def slot (i : Fin 15) := 0x1b844 + 4 * i.val

def Table (domain : Nat → Prop) (m : RAM) (start : Nat) :=
  ∀ i : Fin 15, Mapped domain 4 (slot i) ∧
    readLE m 4 (slot i) = address (start + offset i.val) ∧
    address (start + offset i.val) < 2^31

theorem Table.ofData (rom : Link.Rodata domain 0x1b4d0 bytes m)
    (within : 944 ≤ bytes.length)
    (words : ∀ i : Fin 15, readLE (Link.dataBytes bytes) 4 (884 + 4 * i.val) =
      address (start + offset i.val) ∧ address (start + offset i.val) < 2^31) :
    Table domain m start := by
  intro i
  obtain ⟨mapped, word⟩ := rom.load (offset := 884 + 4 * i.val) (n := 4) (by omega)
  rw [← Nat.add_assoc] at mapped word
  exact ⟨mapped, word.trans (words i).1, (words i).2⟩

def test (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 11) 0)) 8 (op.plus (w 10) 0)
  put (put t 11 (op.plus 0 14)) 10 (op.plus 0 0)

def jump (op : Alu) (w : Registers) (dest : Nat) :=
  let t := put w 9 (op.plus (w 13) 0)
  let shift := op.left (w 12) 2
  let t := put (put t 11 shift) 13 0x1c000
  let addr := op.plus 0x1c000 (2^64-1980)
  let t := put (put t 13 addr) 11 (op.plus addr shift)
  put t 11 (op.signed 32 dest)

structure Entry (code : List Insn) (start : Nat) : Prop extends Layout code start where
  guard : ∀ op w, runSegment code op 5 (start+9) w =
    let t := test op w
    if op.plus 0 14 < w 12 then .tail (address (start+688)) t
    else .tail (address (start+14)) t
  select : ∀ op w, runSegment code op 7 (start+14) w =
    .read 4 (op.plus (op.plus (op.plus 0x1c000 (2^64-1980)) (op.left (w 12) 2)) 0) fun dest =>
      let t := jump op w dest
      dispatch code.length (jalrTarget (t 11) 0) t (runSegment code op 0)

private theorem indirect (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+14) w m)
    (table : Table domain m start) (index : w 12 = i.val) :
    Link.AtPC text domain s (fuel+7) (start+offset i.val)
      (jump rv w (address (start+offset i.val))) m := by
  have addr : ∀ j : Fin 15,
      rv.plus (rv.plus (rv.plus 0x1c000 (2^64-1980)) (rv.left j.val 2)) 0 = slot j := by
    decide +kernel
  obtain ⟨mapped, word, small⟩ := table i
  apply hit.then_segment image (by decide)
  rw [code.select, index, addr]
  refine Link.Reaches.load mapped word ?_
  have go : jump rv w (address (start+offset i.val)) 11 = address (start+offset i.val) :=
    if_pos small
  dsimp only
  rw [go, target_aligned (by omega) (by unfold address origin; omega), dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

structure Active (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13
  kind : w 12 = v 12
  reader : w 18 = v 11
  zero : w 10 = 0

theorem Entry.run (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (stack : Stack domain v pc)
    (index : v 12 = i.val) (table : Table domain (saved v m) start) :
    ∃ w, Active domain v w pc (saved v m) ∧
      Link.AtPC text domain s (fuel+21) (start+offset i.val) w (saved v m) := by
  obtain ⟨pushed, frame⟩ := code.enter image hit stack
  let r := put v 2 (base v)
  have eq (k : Nat) : rv.plus (v k) 0 = v k := Nat.mod_eq_of_lt (stack.fits k)
  have small : ¬rv.plus 0 14 < r 12 := by
    change ¬14 < v 12
    omega
  have testStep := code.guard rv r
  dsimp only at testStep
  rw [if_neg small] at testStep
  have selected := indirect code image (pushed.then_tail image (by decide) testStep) table index
  refine ⟨_, ?_, selected⟩
  refine ⟨?_, eq 10, eq 13, rfl, eq 11, rfl⟩
  have kept (op : Alu) (d : Nat) :
      Frame domain v (jump op (test op r) d) pc (saved v m) := by
    unfold jump test
    iterate 10 refine Frame.put ?_ _ _ (by decide)
    exact frame
  exact kept _ _

theorem Entry.outOfRange (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m) (stack : Stack domain v pc)
    (outside : 14 < v 12) :
    ∃ u, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s (fuel+24) pc u (saved v m) := by
  obtain ⟨pushed, frame⟩ := code.enter image hit stack
  let r := put v 2 (base v)
  have guard := code.guard rv r
  dsimp only at guard
  rw [if_pos (show rv.plus 0 14 < r 12 from outside)] at guard
  have live (op : Alu) : Frame domain v (test op r) pc (saved v m) := by
    unfold test
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact frame
  exact (live rv).finish code.toLayout image (pushed.then_tail image (by decide) guard)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
