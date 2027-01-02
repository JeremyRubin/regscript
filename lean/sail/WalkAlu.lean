import WalkHelper
import WalkOperandSwitch
import RegScript.Extensions.Alu

/-! The scanner reads both ALU fields before deciding whether the
group is assigned. It does not inspect the Boolean literal holes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def layout : Helper :=
  ⟨80, 40, [(1,72),(8,64),(9,56),(18,48),(19,40)], by decide, by decide,
    by decide, by decide, by decide, by decide⟩

def args (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 19) 0)) 11 (op.plus (w 12) 0)
  put (put t 12 (op.plus (w 13) 0)) 13 (op.plus (w 8) 0)

def first (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 13) 0)) 8 (op.plus (w 12) 0)
  let t := put (put t 19 (op.plus (w 11) 0)) 9 (op.plus (w 10) 0)
  put (put t 11 (op.plus (w 2) 39)) 10 (op.plus (t 19) 0)

def second (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 38)) 10 (op.plus (w 19) 0)

def classified (op : Alu) (w : Registers) (x y : Nat) :=
  let row := op.mask (op.left x 2) 992
  let slot := op.join row (op.right y 3)
  let complete := op.ltU slot 996
  let t := put (put w 12 x) 11 y
  let t := put (put t 10 (op.left x 2)) 10 row
  let t := put (put t 13 (op.right y 3)) 13 slot
  let t := put (put t 10 complete) 10 (op.xor complete 1)
  put t 10 (op.plus (op.xor complete 1) 1)

structure Code (code : List Insn) (start site byte : Nat) : Prop where
  args : ∀ op w, runSegment code op 6 (start+234) w =
    runSegment code op 2 (start+238) (Grouped.args op w)
  call : Replay.callTarget code (start+238) = some (address site)
  back : ∀ w, runSegment code rv 1 (start+240) w = .tail (address (start+154)) w
  push : layout.prologue code site
  first : ∀ op w, runSegment code op 8 (site+6) w =
    runSegment code op 2 (site+12) (Grouped.first op w)
  left : Replay.callTarget code (site+12) = some (address byte)
  leftOK : ∀ w, runSegment code rv 1 (site+14) w =
    if w 10 = 0 then .tail (address (site+78)) w else .tail (address (site+15)) w
  second : ∀ op w, runSegment code op 4 (site+15) w =
    runSegment code op 2 (site+17) (Grouped.second op w)
  right : Replay.callTarget code (site+17) = some (address byte)
  rightOK : ∀ w, runSegment code rv 1 (site+19) w =
    if w 10 = 0 then .tail (address (site+78)) w else .tail (address (site+20)) w
  classify : ∀ w, w 18 ≠ 0 → runSegment code rv 10 (site+20) w =
    .read 1 (rv.plus (w 2) 39) fun x =>
      .read 1 (rv.plus (w 2) 38) fun y =>
        .tail (address (site+78)) (classified rv w x y)
  pop : Link.Epilogue code (site+78) layout.size layout.regs

structure Reader (text : List Nat) (start site byte : Nat) : Prop where
  code : Code (loadLinked text 0) start site byte
  exit_ : ScanExit text start
  leaf : Link.Leaf text byte rsByteBytes

theorem slot_eq (x y : UInt8) :
    rv.join (rv.mask (rv.left x.toNat 2) 992) (rv.right y.toNat 3) = Extensions.Alu.slot x y := by
  have row : rv.mask (rv.left x.toNat 2) 992 = 32 * (x.toNat / 8) :=
    (show ∀ i : Fin 256, rv.mask (rv.left i.val 2) 992 = 32 * (i.val / 8) by
      decide +kernel) x.toFin
  have col : rv.right y.toNat 3 = y.toNat / 8 := Nat.shiftRight_eq_div_pow _ 3
  rw [row, col]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 5) (b := y.toNat / 8)
    (by have := y.toNat_lt; omega) (x.toNat / 8)).symm

theorem classified_status (w : Registers) (x y : UInt8) :
    classified rv w x.toNat y.toNat 10 =
      if Extensions.Alu.slot x y ≥ 996 then 2 else 1 := by
  change rv.plus (rv.xor (sltu (rv.join (rv.mask (rv.left x.toNat 2) 992)
    (rv.right y.toNat 3)) 996) 1) 1 = _
  rw [slot_eq, sltu]
  split <;> rename_i h
  · rw [if_neg (by omega)]; rfl
  rw [if_pos (by omega)]; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
