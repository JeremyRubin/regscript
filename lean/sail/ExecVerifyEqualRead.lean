import ExecVerifyEqualReadTake

/-! A scanned right operand determines the continuation of
  VERIFY_EQUAL. Selectors call rs_source. Both literal widths
  supply the exact span without touching the left descriptor. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier ReleaseEqualFields

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a z : RAM}
  {text : List Nat} {pc start fuel byte take source p len : Nat} {bs xs rest : List UInt8}
  {tag n : UInt8}

namespace EqualRead

theorem missing (code : EqualRead (loadLinked text 0) start byte take source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+259) w m)
    (active : EqualActive domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have test := code.left w
  rw [if_pos zero] at test
  obtain ⟨_, kept, status, done⟩ :=
    active.toFrame.finish layout image (hit.then_tail image (by decide) test)
  exact ⟨_, _, kept, status.trans zero, done⟩

theorem second {ok : Bool} (code : EqualRead (loadLinked text 0) start byte take source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+464) w m)
    (active : EqualActive domain v w pc m) (status : w 10 = ok.toNat) :
    if ok then Link.AtPC text domain s (fuel+1) (start+465) w m
    else PolicyOp.Answer text domain s v pc m false := by
  have test := code.right w
  cases ok with
  | true =>
    rw [status, if_neg (by decide)] at test
    exact hit.then_tail image (by decide) test
  | false =>
    rw [if_pos (show w 10 = 0 from status)] at test
    obtain ⟨_, kept, bit, done⟩ :=
      active.toFrame.finish layout image (hit.then_tail image (by decide) test)
    exact ⟨_, _, kept, bit.trans status, done⟩

private theorem selected (code : EqualRead (loadLinked text 0) start byte take source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+269) w m)
    (active : EqualActive domain v w pc m) (field : w 10 = rv.signed 8 tag.toNat)
    (room : v 10+360 ≤ 2^64) :
    ∃ k t, EqualActive domain v t pc m ∧ t 10 = v 10 ∧ t 12 = base v+16 ∧
      SourceOp.Args t (start+464) tag ∧ Link.AtPC text domain s k source t m := by
  let a := put w 11 (rv.mask (w 10) 255)
  let u := put (args rv a 8) 1 (address (start+464))
  have convert := hit.then_tail image (by decide) (code.selector rv w)
  have setup := convert.then_tail image (by decide) (code.invoke rv a)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.select _)
  have live : EqualActive domain v u pc m :=
    (((active.put 11 _ (by decide)).put 12 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  have machine : u 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have selector : u 11 = tag.toNat := by
    change rv.mask (w 10) 255 = _
    rw [field, (WalkBatch.Equality.tag_bits tag).2.1]
  have := active.stack.top
  have := active.stack.fits 2
  have ptr : u 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨_, u, live, machine, ptr, ⟨rfl, code.room, selector, by omega, by omega⟩, call⟩

theorem run (rhs : Right) (code : EqualRead (loadLinked text 0) start byte take source)
    (byteLeaf : Link.Leaf text byte rsByteBytes) (takeLeaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (start+259) w m)
    (active : EqualActive domain v w pc m) (status : w 10 = 1) (packed : Packed domain v m)
    (mapped : Mapped domain 1648 (base v)) (header : Mapped domain 24 (v 11))
    (above : v 2 ≤ v 11) (wire : Mapped domain len p) (nonnull : p ≠ 0)
    (room : p+len < 2^64) (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (rhs.wire++rest)) :
    ∃ a k t, EqualScratch v a m ∧ OperandReader (v 11) p len a rest ∧ EqualActive domain v t pc a ∧
      match rhs with
      | .selected sel _ =>
        t 10 = v 10 ∧ t 12 = base v+16 ∧ SourceOp.Args t (start+464) sel ∧
          Link.AtPC text domain s k source t a
      | .literal _ data _ =>
        ∃ ptr, readLE a 8 (base v+16) = ptr ∧ readLE a 8 (base v+24) = data.length ∧
          SourceOp.Borrow domain a ptr data ∧ p ≤ ptr ∧ ptr+data.length ≤ p+len ∧
          data.length ≤ 255 ∧ Link.AtPC text domain s k (start+465) t a := by
  cases rhs with
  | selected sel small =>
    change OperandReader _ _ _ m (sel::rest) at input
    obtain ⟨a, _, _, same, tail, live, _, field, next⟩ :=
      code.readTag byteLeaf hit active status packed mapped header above wire apart input
    rw [if_pos small] at next
    obtain ⟨k, t, held, args⟩ := code.selected byteLeaf.toImage next live field packed.room
    exact ⟨a, k, t, same, tail, held, args⟩
  | literal n data width =>
    rw [literalWire] at input
    obtain ⟨_, _, _, first, body, live, tagSlot, field, next⟩ :=
      code.readTag byteLeaf hit active status packed mapped header above wire apart input
    rw [if_neg (high n)] at next
    obtain ⟨_, _, _, more, payload, held, tag, size, step⟩ :=
      code.literalWidth byteLeaf next live tagSlot field mapped header above wire apart body
    obtain ⟨a, k, t, stored, tail, ready, ptr, address, length, value, lo, hi, done⟩ :=
      code.literal takeLeaf step held (size.trans width.symm) tag mapped header above wire
        nonnull room apart payload
    exact ⟨a, k, t, stored.trans (more.trans first), tail, ready, ptr, address, length,
      value, lo, hi, by have := n.toNat_lt; omega, done⟩

end EqualRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
