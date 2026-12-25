import Link.Tail
import RegScript.RV.Verifier.OperandReader
import ExecPolicySizeTail

/-! JOIN and CHAIN read a selector count before tail-calling the same
  segment-list decoder as HASH. The caller has already checked that
  the count byte is present in the instruction frame. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {start fuel p len header : Nat}
  {count : UInt8} {bs : List UInt8}

def loadedCount (w : Registers) (len pos : Nat) :=
  put (put w 15 len) 14 pos

def readCount (op : Alu) (w : Registers) (ptr b : Nat) :=
  let t := put (put w 15 ptr) 16 (op.plus (w 14) 1)
  put (put t 14 (op.plus ptr (w 14))) 14 b

structure CountCode (code : List Insn) (header start : Nat) : Prop where
  check : ∀ op w, runSegment code op 3 header w =
    .read 8 (op.plus (w 11) 8) fun len =>
    .read 8 (op.plus (w 11) 16) fun pos =>
      let t := loadedCount w len pos
      if pos ≠ len then .tail (address (header+5)) t else .tail (address (header+3)) t
  load : ∀ op w, runSegment code op 5 (header+5) w =
    .read 8 (op.plus (w 11) 0) fun ptr =>
    .write 8 (op.plus (w 11) 16) (op.plus (w 14) 1) <|
    .read 1 (op.plus (op.plus ptr (w 14)) 0) fun b =>
      .tail (address (header+10)) (readCount op w ptr b)
  jump : Link.tailTarget code (header+10) = some (address start)

theorem CountCode.enter (code : CountCode (loadLinked text 0) header start)
    (fits : ∀ i, v i < 2^64) (image : Link.Image text) (hit : Link.AtPC text domain s fuel header v m)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (count::bs)) :
    ∃ t, Preserved v t ∧ (∀ i, t i < 2^64) ∧ t 1 = v 1 ∧ t 10 = v 10 ∧
      t 11 = v 11 ∧ t 12 = v 12 ∧ t 13 = v 13 ∧ t 14 = count.toNat ∧
      Link.AtPC text domain s (fuel+3+5+2) start t
        (OperandReader.advance (v 11) len (count::bs) 1 m) := by
  let pos := len-(count::bs).length
  let r := loadedCount v len pos
  have left := input.remaining
  have := input.fits
  have := input.room
  have := input.range
  have apart := input.separate
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have next : Link.AtPC text domain s (fuel+3) (header+5) r m := by
    apply hit.then_segment image (by decide)
    rw [code.check, show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_pos (Nat.ne_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  have loaded : Link.AtPC text domain s (fuel+3+5) (header+10)
      (readCount rv r p count.toNat) (OperandReader.advance (v 11) len (count::bs) 1 m) := by
    apply next.then_segment image (by decide)
    rw [code.load, show r 11 = v 11 from rfl, show r 14 = pos from rfl,
      show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pos 1 = pos+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i lo (by omega)) input.data ?_
    refine Link.Reaches.store rfl ?_
    rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
      show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) ?_
      (Link.Reaches.tail _ _ _ _)
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (input.bytes 0 count rfl)
  obtain ⟨upper, jump⟩ := Link.tailJump code.jump
  have done := loaded.then_tail image (by decide) (jump _)
  refine ⟨_, ?_, PolicyOp.Size.AtWord.fits done fits ?_, rfl, rfl, rfl, rfl, rfl, rfl, done⟩
  · unfold readCount r loadedCount
    iterate 6 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ rfl)
    exact Preserved.put_reg _ _ _ rfl
  intro i outside
  unfold readCount r loadedCount
  simp only [put, if_neg (show i ≠ 6 by omega), if_neg (show i ≠ 14 by omega),
    if_neg (show i ≠ 15 by omega), if_neg (show i ≠ 16 by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
