import BaseSkip
import Link.Rodata

/-! The compiled zero-width mask and the fixed operand table are
  checked independently against the imported C initializer. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def width (i : Nat) := program.widths[i]?.getD 0

def invalid (op : Alu) (i : Nat) :=
  op.mask (op.right (op.plus 0xe000 (2^64-146)) (i%64)) 1

def maskRegs (op : Alu) (w : Registers) :=
  let hi := op.plus 0xe000 (2^64-146)
  let t := put (put w 10 0xe000) 10 hi
  put (put t 10 (op.right hi (w 11 % 64))) 10 (invalid op (w 11))

def lookup (op : Alu) (w : Registers) :=
  let base := op.plus 0x1a000 (2^64-1372)
  put (put (put w 10 0x1a000) 10 base) 10 (op.plus base (w 11))

structure Fixed (code : List Insn) (l : Site) : Prop where
  guard : ∀ op w, runSegment code op 5 (l.start+34) w =
    let t := maskRegs op w
    if t 10 = 0 then .tail (address (l.start+41)) t else .tail (address (l.start+39)) t
  fail : ∀ op w, runSegment code op 2 (l.start+39) w =
    .tail (address (l.start+49)) (put w 10 (op.plus 0 0))
  load : ∀ op w, runSegment code op 4 (l.start+41) w =
    let t := lookup op w
    .read 1 (op.plus (t 10) 0) fun n => .tail (address (l.start+45)) (put t 11 n)

structure Widths (domain : Nat → Prop) (m : RAM) : Prop where
  mapped : Mapped domain 16 0x19aa4
  values : ∀ i, i < 16 → readLE m 1 (0x19aa4 + i) = width i

variable {domain : Nat → Prop} {v w : Registers} {pc p len fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {l : Site} {bs : List UInt8}

theorem Widths.of_rodata (rom : Link.Rodata domain 0x19890 bytes m)
    (within : 548 ≤ bytes.length)
    (eq : ∀ i : Fin 16, readLE (Link.dataBytes bytes) 1 (532 + i.val) = width i.val) :
    Widths domain m := by
  refine ⟨fun i lo hi => rom.mapped i (by omega) (by omega), ?_⟩
  intro i bound
  have load := rom.load (offset := 532 + i) (n := 1) (by omega)
  rw [← Nat.add_assoc] at load
  exact load.2.trans (eq ⟨i, bound⟩)

theorem Widths.saved (h : Widths domain m) (r : Resources domain v p len pc)
    (safe : 0x19ab4 ≤ base v ∨ v 2 ≤ 0x19aa4) :
    Widths domain (Base.saved v m) := by
  refine ⟨h.mapped, fun i bound => (read_same _ _ ?_).trans (h.values i bound)⟩
  exact fun j lo hi => r.unchanged j (by omega)

theorem mask_width {i : Nat} (bound : i < 16) : invalid rv i = 0 ↔ width i ≠ 0 := by
  have all : ∀ k : Fin 16, invalid rv k.val = 0 ↔ width k.val ≠ 0 := by
    unfold width
    rw [widths]
    decide +kernel
  exact all ⟨i,bound⟩

theorem Fixed.read (code : Fixed (loadLinked text 0) l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (l.start+41) w a) (op : w 11 = v 11)
    (bound : v 11 < 16) (table : Widths domain a) :
    Link.AtPC text domain s (fuel+4) (l.start+45)
      (put (lookup rv w) 11 (width (v 11))) a := by
  apply hit.then_segment image (by decide)
  rw [code.load]
  have addr (alu : Alu) :
      lookup alu w 10 = alu.plus (alu.plus 0x1a000 (2^64-1372)) (w 11) := rfl
  dsimp only
  rw [addr, op, show rv.plus 0x1a000 (2^64-1372) = 0x19aa4 by rfl,
    show rv.plus 0x19aa4 (v 11) = 0x19aa4 + v 11 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (0x19aa4 + v 11) 0 = 0x19aa4 + v 11 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => table.mapped i (by omega) (by omega))
    (table.values _ bound) (Link.Reaches.tail _ _ _ _)

theorem Fixed.run (code : Fixed (loadLinked text 0) l) (tail : Skip (loadLinked text 0) l)
    (leaf : Link.Leaf text l.take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (l.start+34) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (op : w 11 = v 11)
    (bound : v 11 < 16) (table : Widths domain a) :
    Done text domain s l v m p len (suffix (.fixed (width (v 11))) bs) := by
  have guard := code.guard rv w
  have active : Active v m (maskRegs rv w) a := by
    unfold maskRegs
    repeat first | exact h | refine Active.write ?_ _ _ (by decide)
  dsimp only at guard
  have test (alu : Alu) : maskRegs alu w 10 = invalid alu (w 11) := rfl
  rw [test, op] at guard
  rw [suffix_fixed]
  split
  · rename_i zero
    rw [if_neg (fun eq => (mask_width bound).mp eq zero)] at guard
    have fail := hit.then_tail leaf.toImage (by decide) guard
    exact ⟨_, _, a, active.write 10 0 (by decide), rfl,
      fail.then_tail leaf.toImage (by decide) (code.fail rv _)⟩
  rename_i assigned
  rw [if_pos ((mask_width bound).mpr assigned)] at guard
  have read := hit.then_tail leaf.toImage (by decide) guard
  have jump := code.read leaf.toImage read op bound table
  refine tail.run leaf jump ?_ r input rfl
  unfold lookup
  repeat first | exact active | refine Active.write ?_ _ _ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base
