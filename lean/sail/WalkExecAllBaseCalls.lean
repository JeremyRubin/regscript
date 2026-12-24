import WalkExecAllBaseTail

/-! Check argument setup and direct call sites for JOIN_BITS, SUM_ABS,
  JOIN and VERIFY_EQUAL, including the two scratch stores in SUM_ABS. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl
open Verifier CSource.Charge

variable {e : Main} {k : Scope} {base pos cursor : Nat} {b : UInt8} {args rest : Bytes}
  {s : Cpu} {a m z : RAM} {w t r : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {data : Payload}

variable {domain : Nat → Prop} {text : List Nat} {site pc fuel dest operand segments source : Nat}

structure ToOperand (code : List Insn) (site operand : Nat) : Prop where
  setup : ∀ op r, runSegment code op 3 site r =
    let u := put (put r 12 (op.plus (r 2) 536)) 10 (op.plus (r 8) 0)
    .tail (address (site+3)) (put u 11 (op.plus (r 18) 0))
  call : RV64.Replay.callTarget code (site+3) = some (address operand)

structure BaseCalls (code : List Insn) (base operand segments source : Nat) : Prop where
  bits : ToOperand code (base+173) operand
  packed : PoolCheck code (base+35) (base+271)
  clear : ∀ op r, runSegment code op 2 (base+37) r =
    (.write 8 (op.plus (r 2) 16) 0 <| .write 8 (op.plus (r 2) 24) 0 <|
      .tail (address (base+39)) r)
  reduction : ToOperand code (base+39) operand
  join : ∀ op r, runSegment code op 4 (base+77) r =
    let u := put (put r 12 (op.plus (r 2) 536)) 13 (op.plus (r 2) 1568)
    let u := put (put u 10 (op.plus (r 8) 0)) 11 (op.plus (r 18) 0)
    .tail (address (base+81)) u
  joinCall : RV64.Replay.callTarget code (base+81) = some (address segments)
  equal : ∀ op r, runSegment code op 3 (base+254) r =
    let u := put (put r 11 (op.mask (r 9) 255)) 12 (op.plus (r 2) 536)
    .tail (address (base+257)) (put u 10 (op.plus (r 8) 0))
  equalCall : RV64.Replay.callTarget code (base+257) = some (address source)

structure BaseInvoke (domain : Nat → Prop) (t u : Registers) (pc ret arg : Nat) (m : RAM) : Prop
    extends BaseOp.ByteCaller domain t u pc m where
  link : u 1 = address ret
  state : u 10 = t 10
  input : u 11 = arg
  buffer : u 12 = BaseOp.base t+536

theorem BaseInvoke.fits {arg ret : Nat}
    (h : BaseInvoke domain t r pc ret arg m) (hit : Link.AtPC text domain s fuel dest r m) :
    ∀ i, r i < 2^64 := by
  obtain ⟨_, _, ready, _⟩ := hit
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = r (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  have quiet : volatile i = false := by simp [volatile]; omega
  have free : i ∉ BaseOp.slots.map Prod.fst := by simp [BaseOp.slots]; omega
  rw [h.fixed i quiet (by omega) free]
  exact h.stack.fits i

private theorem callArgs (active : BaseOp.ByteCaller domain t r pc m) :
    rv.plus (r 8) 0 = t 10 ∧ rv.plus (r 18) 0 = t 11 ∧
      rv.plus (r 2) 536 = BaseOp.base t+536 := by
  rw [active.machine, active.reader, active.sp]
  have := active.stack.top
  have := active.stack.fits 2
  exact ⟨Nat.mod_eq_of_lt (active.stack.fits 10), Nat.mod_eq_of_lt (active.stack.fits 11),
    Nat.mod_eq_of_lt (by omega)⟩

theorem ToOperand.run (code : ToOperand (loadLinked text 0) site operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site r m)
    (active : BaseOp.ByteCaller domain t r pc m) :
    ∃ u, BaseInvoke domain t u pc (site+5) (t 11) m ∧
      Link.AtPC text domain s (fuel+5) operand u m := by
  have atCall := hit.then_tail image (by decide) (code.setup rv _)
  have done := atCall.then_tail image (by decide) (RV64.Replay.direct_call code.call _)
  refine ⟨_, ?_, done⟩
  obtain ⟨machine, reader, buffer⟩ := callArgs active
  refine ⟨⟨?_, active.machine, active.dest, active.reader⟩, rfl, machine, reader, buffer⟩
  iterate 4 refine BaseOp.Frame.put ?_ _ _ (by decide)
  exact active.toFrame

def reductionRAM (t : Registers) (m : RAM) :=
  storeLE (storeLE m 8 (BaseOp.base t+16) 0) 8 (BaseOp.base t+24) 0

theorem reductionRAM.keep {i : Nat} (away : i < BaseOp.base t+16 ∨ BaseOp.base t+32 ≤ i) :
    reductionRAM t m i = m i := by
  unfold reductionRAM
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem BaseEntry.readOperand (h : BaseEntry e base k pos b args rest s w t r m work calls)
    (code : BaseCalls (loadLinked e.text 0) base operand segments source)
    (image : Link.Image e.text) (family : b.toNat/16 = 4 ∨ b.toNat/16 = 10) :
    let bits := b.toNat/16 = 4
    let z := if bits then m else reductionRAM t m
    ∃ u fuel, BaseInvoke e.domain t u (e.start+356) (base + if bits then 178 else 44) (t 11) z ∧
      Link.AtPC e.text e.domain s fuel operand u z := by
  obtain ⟨fuel, hit⟩ := h.hit
  dsimp only
  rcases family with eq|eq
  · rw [if_pos eq, if_pos eq]
    rw [eq] at hit
    obtain ⟨u, live, done⟩ := code.bits.run image hit h.active.byteCaller
    exact ⟨u, _, live, done⟩
  rw [eq] at hit ⊢
  simp only [show (10:Nat) ≠ 4 by decide, ↓reduceIte]
  have next := code.packed.packed image hit h.active h.packed
  let u := put r 10 (readLE m 8 (t 10+352))
  have := h.active.stack.top
  have := h.active.stack.fits 2
  have init : Link.AtPC e.text e.domain s (fuel+2+2) (base+39) u (reductionRAM t m) := by
    apply next.then_segment image (by decide)
    change Link.Reaches _ (runSegment _ _ 2 (base+37) u) _ _
    rw [code.clear, show u 2 = BaseOp.base t from h.active.sp,
      show rv.plus (BaseOp.base t) 16 = BaseOp.base t+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (BaseOp.base t) 24 = BaseOp.base t+24 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  have active : BaseOp.ByteCaller e.domain t u (e.start+356) (reductionRAM t m) := by
    refine ⟨(h.active.put 10 _ (by decide)).keep (fun _ _ => rfl) ?_,
      h.active.machine, h.active.dest, h.active.reader⟩
    exact fun _ lo _ => reductionRAM.keep (by omega)
  obtain ⟨v, live, done⟩ := code.reduction.run image init active
  exact ⟨v, _, live, done⟩

theorem BaseEntry.join (h : BaseEntry e base k pos b args rest s w t r m work calls)
    (code : BaseCalls (loadLinked e.text 0) base operand segments source)
    (image : Link.Image e.text) (family : b.toNat/16 = 6) :
    ∃ u fuel, BaseInvoke e.domain t u (e.start+356) (base+83) (t 11) m ∧
      u 13 = BaseOp.base t+1568 ∧ Link.AtPC e.text e.domain s fuel segments u m := by
  obtain ⟨_, hit⟩ := h.hit
  rw [family] at hit
  have atCall := hit.then_tail image (by decide) (code.join rv _)
  have done := atCall.then_tail image (by decide) (RV64.Replay.direct_call code.joinCall _)
  have := h.active.stack.top
  have := h.active.stack.fits 2
  refine ⟨_, _, ?_, ?_, done⟩
  · obtain ⟨machine, reader, buffer⟩ := callArgs h.active.byteCaller
    refine ⟨⟨?_, h.active.machine, h.active.dest, h.active.reader⟩, rfl, machine, reader, buffer⟩
    iterate 5 refine BaseOp.Frame.put ?_ _ _ (by decide)
    exact h.active.toFrame
  change rv.plus (r 2) 1568 = _
  rw [h.active.sp]; exact Nat.mod_eq_of_lt (by omega)

theorem BaseEntry.equal (h : BaseEntry e base k pos b args rest s w t r m work calls)
    (code : BaseCalls (loadLinked e.text 0) base operand segments source)
    (image : Link.Image e.text) (family : b.toNat/16 = 12) :
    ∃ u fuel, BaseInvoke e.domain t u (e.start+356) (base+259) (t 13) m ∧
      Link.AtPC e.text e.domain s fuel source u m := by
  obtain ⟨_, hit⟩ := h.hit
  rw [family] at hit
  have atCall := hit.then_tail image (by decide) (code.equal rv _)
  have done := atCall.then_tail image (by decide) (RV64.Replay.direct_call code.equalCall _)
  obtain ⟨machine, _, buffer⟩ := callArgs h.active.byteCaller
  refine ⟨_, _, ?_, done⟩
  refine ⟨⟨?_, h.active.machine, h.active.dest, h.active.reader⟩, rfl, machine, ?_, buffer⟩
  · iterate 4 refine BaseOp.Frame.put ?_ _ _ (by decide)
    exact h.active.toFrame
  change rv.mask (r 9) 255 = _
  rw [h.active.dest, h.abi.dst]
  exact (show ∀ i : Fin 16, rv.mask i.val 255 = i.val by decide +kernel)
    ⟨b.toNat%16, by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
