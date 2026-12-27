import ExecReductionReadCode
import WalkOperandFields

/-! The source byte doubles as the constant on the scalar path. Both
  byte reads leave the operand descriptors and saved registers intact. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionRead

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte source p len : Nat}
  {src flags : UInt8} {rest : List UInt8}

theorem missing (code : ReductionRead (loadLinked text 0) start byte source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+42) w m)
    (active : ByteCaller domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have test := code.first w
  rw [if_pos zero] at test
  exact active.failed layout image (hit.then_tail image (by decide) test) zero

theorem run (code : ReductionRead (loadLinked text 0) start byte source)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+42) w m)
    (active : ByteCaller domain v w pc m) (one : w 10 = 1)
    (mapped : Mapped domain 1648 (base v)) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (src::flags::rest)) :
    ∃ a u n, ReductionScratch v a m ∧ OperandReader (v 11) p len a rest ∧
      ByteCaller domain v u pc a ∧ readLE a 1 (base v+1583) = src.toNat ∧
      readLE a 1 (base v+1567) = flags.toNat ∧
      (if flags.toNat < 128 then u 10 = flags.toNat ∧ Link.AtPC text domain s n (start+56) u a
       else Link.AtPC text domain s n (start+447) u a) := by
  have image := leaf.toImage
  have first := code.first w
  rw [one, if_neg (by decide)] at first
  have := active.stack.top
  have := active.stack.fits 2
  let z := readRAM v 1583 len (src::flags::rest) m
  let a := readRAM v 1567 len (flags::rest) z
  obtain ⟨t, left, next⟩ := code.selector.run leaf (hit.then_tail image (by decide) first)
    active (by decide) above header (fun _ => wire) input
  have present := code.present t
  rw [show t 10 = 1 from left.result, if_neg (by decide)] at present
  have tail : OperandReader (v 11) p len z (flags::rest) :=
    readRAM.tail input (by omega) (by omega)
  obtain ⟨r, right, back⟩ := code.flag.run leaf (next.then_tail image (by decide) present)
    left.toByteCaller (by decide) above header (fun _ => wire) tail
  have valid := code.valid r
  rw [show r 10 = 1 from right.result, if_neg (by decide)] at valid
  have read := back.then_tail image (by decide) valid
  have same : ReductionScratch v a m := by
    intro i tmp rd
    unfold a z
    rw [readRAM.keep _ (by omega) rd, readRAM.keep _ (by omega) rd]
  have endReader : OperandReader (v 11) p len a rest := readRAM.tail tail (by omega) (by omega)
  have selector : readLE a 1 (base v+1583) = src.toNat := by
    refine (read_same _ _ ?_).trans (show readLE z 1 (base v+1583) = src.toNat from readRAM.value)
    exact fun i lo hi => readRAM.keep i (by omega) (by omega)
  have flag : readLE a 1 (base v+1567) = flags.toNat := readRAM.value
  let u := put r 10 (rv.signed 8 flags.toNat)
  have held : ByteCaller domain v u pc a := right.toByteCaller.temp 10 _ (by decide)
  obtain ⟨sign, mask, _⟩ := WalkBatch.Equality.tag_bits flags
  have test : Link.AtPC text domain s (fuel+37)
      (if flags.toNat < 128 then start+55 else start+447) u a := by
    apply read.then_segment image (k := 2) (by decide)
    rw [code.kind, right.sp,
      show rv.plus (base v) 1567 = base v+1567 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) flag ?_
    change Link.Reaches domain (if rv.signedKey (rv.signed 8 flags.toNat) < rv.signedKey 0
      then _ else _) _ _
    split <;> rename_i signed
    · rw [if_neg (sign.mp signed)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (Decidable.not_not.mp (mt sign.mpr signed))]
    exact Link.Reaches.tail _ _ _ _
  by_cases scalar : flags.toNat < 128
  · rw [if_pos scalar] at test
    have step := test.then_tail image (by decide) (code.scalar rv u)
    refine ⟨a, _, fuel+38, same, endReader, held.temp 10 (rv.mask (u 10) 255) (by decide), selector, flag, ?_⟩
    rw [if_pos scalar]
    exact ⟨mask, step⟩
  rw [if_neg scalar] at test
  exact ⟨a, u, fuel+37, same, endReader, held, selector, flag, by rw [if_neg scalar]; exact test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionRead
