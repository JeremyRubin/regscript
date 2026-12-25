import ExecVerifyEqualReadCode
import WalkEqualTag

/-! Both calls to rs_byte are justified by the scanned operand.
  The first return also preserves the nonzero packed-mode pointer. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier ReleaseEqualFields

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a z : RAM}
  {text : List Nat} {pc start fuel byte take source p len : Nat} {bs xs rest : List UInt8}
  {tag n : UInt8}

theorem ByteCall.equal {site offset : Nat}
    (code : ByteCall (loadLinked text 0) site offset byte) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel site w m) (active : EqualActive domain v w pc m)
    (slot : 1568 ≤ offset ∧ offset < 1584) (header : Mapped domain 24 (v 11))
    (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (tag::bs)) :
    let a := readRAM v offset len (tag::bs) m
    ∃ u, EqualActive domain v u pc a ∧ u 9 = w 9 ∧ u 10 = 1 ∧
      EqualScratch v a m ∧ OperandReader (v 11) p len a bs ∧
      Link.AtPC text domain s (fuel+16) (site+4) u a := by
  have := active.stack.top
  have := active.stack.fits 2
  have setup := hit.then_tail leaf.toImage (by decide) (code.setup rv w)
  have call := setup.then_tail leaf.toImage (by decide) (Replay.direct_call code.call _)
  let t := put (put (put w 11 (rv.plus (w 2) offset)) 10 (rv.plus (w 18) 0)) 1 (address (site+4))
  have rd : t 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : t 11 = base v+offset := by
    change rv.plus (w 2) offset = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, kept, ok, done, tail, _⟩ :=
    operand_byte (v := t) (pc := site+4) leaf call rfl rd dst header wire input
      (by omega) (by omega) (by omega)
  have held : EqualActive domain v t pc m :=
    ((active.put 11 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  have same : EqualScratch v (readRAM v offset len (tag::bs) m) m :=
    fun i _ tmp cursor => readRAM.keep i (by omega) cursor
  exact ⟨u, held.retain kept above same, kept 9 rfl, ok, same, tail, done⟩

namespace EqualRead

theorem readTag (code : EqualRead (loadLinked text 0) start byte take source)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+259) w m)
    (active : EqualActive domain v w pc m) (status : w 10 = 1) (packed : Packed domain v m)
    (mapped : Mapped domain 1648 (base v))
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (input : OperandReader (v 11) p len m (tag::bs)) :
    ∃ a k t, EqualScratch v a m ∧ OperandReader (v 11) p len a bs ∧ EqualActive domain v t pc a ∧
      readLE a 1 (base v+1583) = tag.toNat ∧ t 10 = rv.signed 8 tag.toNat ∧
      Link.AtPC text domain s k (if tag.toNat < 128 then start+269 else start+518) t a := by
  have image := leaf.toImage
  have first := code.left w
  rw [status, if_neg (by decide)] at first
  have next := hit.then_tail image (by decide) first
  let t := put w 9 (readLE m 8 (v 10+352))
  have := packed.room
  have pool : Link.AtPC text domain s (fuel+1+1) (start+261) t m := by
    apply next.then_segment image (by decide)
    rw [code.pool, active.machine, show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load packed.mapped rfl (Link.Reaches.tail _ _ _ _)
  obtain ⟨u, live, saved, one, same, tail, back⟩ := code.tag.equal leaf pool
    (active.put 9 _ (by decide)) (by decide) header above wire apart input
  have mode := code.mode u
  rw [saved, if_neg (show t 9 ≠ 0 from packed.pool)] at mode
  have ok := code.present u
  rw [one, if_neg (by decide)] at ok
  have atKind := (back.then_tail image (by decide) mode).then_tail image (by decide) ok
  have := live.stack.top
  have := live.stack.fits 2
  refine ⟨_, fuel+1+1+16+1+1+2, _, same, tail, live.put 10 (rv.signed 8 tag.toNat) (by decide),
    readRAM.value, rfl, ?_⟩
  apply atKind.then_segment image (by decide)
  rw [code.kind, live.sp, show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) readRAM.value ?_
  have signed := (WalkBatch.Equality.tag_bits tag).1
  dsimp only
  rw [show put u 10 (rv.signed 8 tag.toNat) 10 = rv.signed 8 tag.toNat from rfl]
  by_cases small : tag.toNat < 128
  · rw [if_neg (fun h => signed.mp h small), if_pos small]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (signed.mpr small), if_neg small]
  exact Link.Reaches.tail _ _ _ _

end EqualRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
