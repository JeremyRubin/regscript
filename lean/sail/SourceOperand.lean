import SourceReturn
import Link.Tail
import RegScript.RV.Verifier.OperandReader

/-! The shared rs_operand path consumes a selector, advances the
  caller's reader and tail-calls rs_source with the same output pointer. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len operand : Nat}
  {sel : UInt8} {bs : List UInt8}

def operandStart (w : Registers) (len pos : Nat) :=
  put (put w 14 len) 13 pos

def operandArgs (op : Alu) (w : Registers) (ptr b : Nat) :=
  let t := put (put w 14 ptr) 15 (op.plus (w 13) 1)
  put (put t 13 (op.plus ptr (w 13))) 11 b

structure OperandCode (code : List Insn) (operand source : Nat) : Prop where
  check : ∀ op w, runSegment code op 3 operand w =
    .read 8 (op.plus (w 11) 8) fun len =>
    .read 8 (op.plus (w 11) 16) fun pos =>
      let t := operandStart w len pos
      if pos ≠ len then .tail (address (operand+5)) t else .tail (address (operand+3)) t
  load : ∀ op w, runSegment code op 5 (operand+5) w =
    .read 8 (op.plus (w 11) 0) fun ptr =>
    .write 8 (op.plus (w 11) 16) (op.plus (w 13) 1) <|
    .read 1 (op.plus (op.plus ptr (w 13)) 0) fun b =>
      .tail (address (operand+10)) (operandArgs op w ptr b)
  jump : Link.tailTarget code (operand+10) = some (address source)

theorem OperandCode.enter (code : OperandCode (loadLinked text 0) operand source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel operand v m)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    ∃ t, Preserved v t ∧ t 10 = v 10 ∧ t 11 = sel.toNat ∧ t 12 = v 12 ∧
      Link.AtPC text domain s (fuel+3+5+2) source t
        (OperandReader.advance (v 11) len (sel::bs) 1 m) := by
  let pos := len-(sel::bs).length
  let r := operandStart v len pos
  have left := input.remaining
  have := input.fits
  have := input.room
  have := input.range
  have apart := input.separate
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have next : Link.AtPC text domain s (fuel+3) (operand+5) r m := by
    apply hit.then_segment image (by decide)
    rw [code.check, show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_pos (Nat.ne_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  have loaded : Link.AtPC text domain s (fuel+3+5) (operand+10)
      (operandArgs rv r p sel.toNat) (OperandReader.advance (v 11) len (sel::bs) 1 m) := by
    apply next.then_segment image (by decide)
    rw [code.load, show r 11 = v 11 from rfl, show r 13 = pos from rfl,
      show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pos 1 = pos+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => header i lo (by omega)) input.data ?_
    refine Link.Reaches.store rfl ?_
    rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
      show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) ?_
      (Link.Reaches.tail _ _ _ _)
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (input.bytes 0 sel rfl)
  obtain ⟨upper, jump⟩ := Link.tailJump code.jump
  refine ⟨put (operandArgs rv r p sel.toNat) 6 upper, ?_, rfl, rfl, rfl, loaded.then_tail image (by decide) (jump _)⟩
  unfold operandArgs r operandStart
  iterate 6 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ rfl)
  exact Preserved.put_reg _ _ _ rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
