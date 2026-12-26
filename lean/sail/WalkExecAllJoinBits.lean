import WalkExecAllJoinBitsFields

/-! The two operands are read in order. Both lookups see the same
  register file, bank rows and ordinal, including aliased spans. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {l r shift width : UInt8} {uint p i : Nat} {ys : Bytes}

private theorem fields (initial : BaseOperands b args rest) (family : b.toNat/16 = 4) :
    ∃ l r shift width, args = [l,r,shift,width] := by
  have size : args.length = 4 := by
    cases initial with
    | shared _ read => exact fixedWidth (by simpa [Wire.frame, family] using read)
    | _ => omega
  match args with
  | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ =>
    simp only [List.length_cons, List.length_nil] at size
    omega

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.joinBits
    (code : BaseOp.JoinRead (loadLinked e.text 0) sites.base sites.byte sites.operand)
    (words : BaseOp.JoinWords (loadLinked e.text 0) sites.base)
    (shiftCode : BaseOp.JoinBitsShift (loadLinked e.text 0) sites.base uint)
    (store : Uint.Code (loadLinked e.text 0) uint writer)
    (write : StepWriter e lengths storage writer)
    (model : JoinBitsEffects effects) :
    BaseBody e (Cells e lengths storage) effects defs sites 4 := by
  intro k pos b args rest st s a z work calls cursor w t q m family _ paid before initial ready
  obtain ⟨l, r, shift, width, rfl⟩ := fields initial.fields family
  obtain ⟨u, _, invoke, hit⟩ := ready
  have first := handler.operand (prior := []) (sel := l) (tail := r::shift::width::rest)
    (ret := sites.base+174) (offset := 536) paid before initial rfl (fun _ _ _ => rfl)
    initial.input invoke.toByteCaller invoke.link invoke.state invoke.input invoke.buffer
    (by decide) hit
  obtain ⟨a1, v, _, writes, right, live, bit, back, data⟩ := first
  have layout := handler.links.entry.toLayout
  have image := handler.move.image
  have next := code.second layout image back live
  have := live.stack.top
  have := initial.abi.reader
  have := initial.abi.sp
  have held (j : Nat) (area : j < BaseOp.base t ∨ t 2 ≤ j)
      (rd : j < t 11+16 ∨ t 11+24 ≤ j) : a1 j = m j := writes j (by omega) rd
  rw [model.run _ _ _ _ _ _ _ (dispatchState st) family paid.data.2.clean, joinBitsResult]
  cases hi : SourceOp.value (dispatchState st).registers (dispatchState st).banks k.ids.head? l with
  | none =>
    rw [hi] at bit
    rw [if_pos (show v 10 = 0 from bit)] at next
    exact handler.rejectBase paid before initial held next
  | some xs =>
    rw [hi] at data bit
    rw [if_neg (by change v 10 = 1 at bit; omega)] at next
    obtain ⟨p, high⟩ := data
    obtain ⟨_, _, active, link, target, rd, out, more⟩ := next
    have low := handler.operand (prior := [l]) (sel := r) (tail := shift::width::rest)
      (offset := 16) paid before initial rfl held right active link target rd out (by decide) more
    obtain ⟨a2, _, _, changed, tail, current, ok, reached, data⟩ := low
    have same (j : Nat) (area : j < BaseOp.base t ∨ t 2 ≤ j)
        (rd : j < t 11+16 ∨ t 11+24 ≤ j) : a2 j = m j :=
      (changed j (by omega) rd).trans (held j area rd)
    rw [Option.bind_some]
    cases lo : SourceOp.value (dispatchState st).registers (dispatchState st).banks
        k.ids.head? r with
    | none =>
      rw [lo] at ok
      exact handler.rejectBase paid before initial same (code.missing layout image reached current ok)
    | some ys =>
      rw [lo] at data ok
      obtain ⟨_, low⟩ := data
      have kept := high.keep (a := a2) (fun j lo hi => changed j (by omega) (by omega))
        (fun j area rd => changed j (by omega) rd)
      exact handler.joinFields code words shiftCode store write paid before initial same tail
        reached current ok kept low

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
