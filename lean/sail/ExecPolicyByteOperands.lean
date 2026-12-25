import ExecPolicyByteFetch

/-! On unary paths the first call leaves the initialized second span
  empty. A binary read may fail independently or alias the first value. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

open Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel i j : Nat} {xs ys : Bytes} {kind : Kind}
variable {source operand addr p len : Nat} {l r : UInt8} {bs : Bytes}
  {work : Work} {x y : Option Bytes}

private theorem FetchCode.secondRead (code : FetchCode (loadLinked text 0) policy operand)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+97) w a) (active : Active domain v w pc a)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len a (r::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (writes : Scratch v a m) (left : Span domain v a 560 i xs) (keep : Retained v i xs)
    (resolve : Resolve text domain s v pc (policy+97) 544 source m r y) :
    Result text domain s v pc policy p len m work bs (some xs) y := by
  let z := OperandReader.advance (v 11) len (r::bs) 1 a
  have cursor : OperandReader (v 11) p len z bs := input.skip (k := 1) (by simp)
  have read : Scratch v z m := writes.next
  obtain ⟨t, call, next⟩ := code.second.fetch reader image hit active (by decide) data.room
    above header wire input
  have right := resolve read call next
  cases y with
  | none => exact ⟨z, read, code.second.failure layout image call right⟩
  | some ys =>
    obtain ⟨j, back, bytes, clear, retained⟩ := right
    obtain ⟨span, same, n, u, frame, endPC⟩ := code.second.success image call (by decide)
      back bytes clear
    have top := active.stack.top
    have := active.stack.fits 2
    have changed := read.span top (by decide : 544+16 ≤ 576) same
    refine ⟨_, changed, n+2, put u 10 ys.length, i, j,
      frame.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl), data.keep ?_,
      slotKeepsReader cursor top above apart (by decide : 544+16 ≤ 576) same,
      left.second (other := 544) keep (by decide) (by decide) (by decide) top above ?_, span,
      safeOfRetained top keep, safeOfRetained top retained, rfl, ?_⟩
    · exact fun k lo hi => changed k (by omega) (by omega)
    · exact fun k slot pos => (same k slot).trans (store_outside _ _ _ _ _ pos)
    apply endPC.then_segment image (by decide)
    rw [code.binary, frame.sp,
      show rv.plus (base v) 552 = base v+552 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
      span.size (.tail _ _ _ _)

theorem FetchCode.run (code : FetchCode (loadLinked text 0) policy operand)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+89) w a) (active : Active domain v w pc a)
    (op : v 12 = kind.code.toNat) (empty : Span domain v a 544 0 [])
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len a (l::following kind r bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (writes : Scratch v a m)
    (first : Resolve text domain s v pc (policy+89) 560 source m l x)
    (second : Resolve text domain s v pc (policy+97) 544 source m r y) :
    Result text domain s v pc policy p len m work bs x (rightValue kind y) := by
  let z := OperandReader.advance (v 11) len (l::following kind r bs) 1 a
  have cursor : OperandReader (v 11) p len z (following kind r bs) :=
    input.skip (k := 1) (by simp)
  have read : Scratch v z m := writes.next
  obtain ⟨t, call, next⟩ := code.first.fetch reader image hit active (by decide) data.room
    above header wire input
  have left := first read call next
  cases x with
  | none =>
    have reject := code.first.failure layout image call left
    cases rightValue kind y <;> exact ⟨z, read, reject⟩
  | some xs =>
    obtain ⟨i, back, bytes, clear, keep⟩ := left
    obtain ⟨span, same, n, u, frame, step⟩ := code.first.success image call (by decide)
      back bytes clear
    have top := active.stack.top
    have input' := slotKeepsReader cursor top above apart (by decide : 560+16 ≤ 576) same
    have changed := read.span top (by decide : 560+16 ≤ 576) same
    have route := code.selectKind image step frame op
    have held := frame.keep (.put_reg _ 10 39 rfl) (fun _ _ _ => rfl)
    conv at input' => arg 5; unfold following
    unfold rightValue
    cases binary : kind.binary <;> rw [binary] at route input' <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at route input' ⊢
    · have exit := code.unary rv (put u 10 39)
      refine ⟨_, changed, _, _, i, 0, held.keep (.put_reg _ 10 0 rfl) (fun _ _ _ => rfl),
        data.keep ?_, input', span, ?_, safeOfRetained top keep, ?_, rfl,
        route.then_tail image (by decide) exit⟩
      · exact fun k lo hi => changed k (by omega) (by omega)
      · apply empty.second (other := 560) (by simp [Retained]) (by decide) (by decide)
          (by decide) top above
        exact fun k slot pos => (same k slot).trans (store_outside _ _ _ _ _ pos)
      simp [Safe]
    exact code.secondRead (r := r) reader layout image route held data header above below wire
      input' apart changed span keep second

theorem Linked.run (linked : Linked text bytes addr policy operand source)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (op : v 12 = kind.code.toNat)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (l::following kind r bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (first : Resolve text domain s v pc (policy+89) 560 source m l x)
    (second : Resolve text domain s v pc (policy+97) 544 source m r y) :
    Result text domain s v pc policy p len m work bs x (rightValue kind y) := by
  have table := linked.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩ kind
  obtain ⟨_, active, enter⟩ := entry.run image hit stack op table
  obtain ⟨z, frame, empty, same, start⟩ := linked.fetch.start image enter active
  have initial : Scratch v (saved v m) m := fun _ area _ => saved.keep stack.room (by omega)
  exact linked.fetch.run linked.reader entry.toLayout image start frame op empty data
    header above below wire
    (slotKeepsReader (input.keep (fun _ live => saved.keep stack.room (by omega)))
      stack.top above apart (by decide : 544+16 ≤ 576) same) apart
    (initial.span stack.top (by decide : 544+16 ≤ 576) same) first second

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
