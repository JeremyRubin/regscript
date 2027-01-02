import WalkExecAllJoinBitsFields

/-! The two operands are read in order. Both lookups see the same
  register file, bank rows and ordinal, including aliased spans. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots policy writer cell take reader uint : Nat}
  {b : UInt8} {args rest : Bytes} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem fields (initial : BaseOperands b args rest) (family : b.toNat/16 = 4) :
    ∃ l r shift, args = [l,r,shift] := by
  have size : args.length = 3 := by
    cases initial with
    | shared mode _ => unfold sharedFamily at mode; omega
    | bits _ size => exact size
    | _ => omega
  match args with
  | [x,y,z] => exact ⟨x,y,z,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ =>
    simp only [List.length_cons, List.length_nil] at size
    omega

private theorem invalidShift (ord : Option Nat) (b l r shift width : UInt8) (st : State)
    (bad : 64 < shift.toNat) : joinBitsResult ord b l r shift width st = none := by
  unfold joinBitsResult
  cases SourceOp.value st.registers st.banks ord l with
  | none => rfl
  | some xs =>
    rw [Option.bind_some]
    cases SourceOp.value st.registers st.banks ord r with
    | none => rfl
    | some ys =>
      rw [Option.bind_some, joinBitsOutput.split, if_pos (.inr (.inr bad))]
      rfl

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.joinBits
    (code : BaseOp.JoinRead (loadLinked e.text 0) sites.base sites.byte sites.source)
    (words : BaseOp.JoinWords (loadLinked e.text 0) sites.base)
    (shiftCode : BaseOp.JoinBitsShift (loadLinked e.text 0) sites.base uint)
    (store : Uint.Code (loadLinked e.text 0) uint writer)
    (write : StepWriter e lengths storage writer)
    (model : JoinBitsEffects effects) :
    BaseBody e (Cells e lengths storage) effects defs sites 4 := by
  intro k pos b args rest st s a z work calls cursor w t q m family _ paid before initial ready
  obtain ⟨l, r, shift, rfl⟩ := fields initial.fields family
  obtain ⟨_, _, invoke, hit⟩ := ready
  have entry := handler.ctrl.entry
  have layout := handler.links.entry.toLayout
  have image := handler.move.image
  obtain ⟨mapped, _, room, _⟩ := initial.readerSpace entry handler.space
  obtain ⟨mem, spills, current, result⟩ := initial.readJoin (sites := sites)
    entry handler.space handler.arena handler.origin before paid code handler.links invoke hit
  have caller := initial.caller.keep spills
  rw [model.run _ _ _ _ _ _ (dispatchState st) family paid.data.2.clean]
  by_cases big : 64 < (shift%128).toNat
  · rw [if_pos big] at result
    rw [invalidShift _ _ _ _ _ _ _ big]
    exact current.failBase handler.control handler.links caller result
  rw [if_neg big] at result
  obtain ⟨_, _, live, raw, low, amount, atLeft⟩ := result
  obtain ⟨_, _, active, saved, target, out, input, reached⟩ :=
    code.invokeLeft image atLeft live room raw
  have first := handler.fetchJoin current caller initial.abi active saved target out (by decide)
    input reached
  obtain ⟨a1, _, _, writes, state, kept, held, fields, bit, back, data⟩ := first
  unfold joinBitsResult
  cases hi : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? (l%128) with
  | none =>
    rw [hi] at bit
    exact state.failBase handler.control handler.links kept (code.missingLeft layout image back held bit)
  | some xs =>
    rw [hi] at data bit
    obtain ⟨_, high⟩ := data
    have selector := (read_same _ _ (fun j lo hi => writes j (by omega))).trans low
    obtain ⟨_, _, active, saved, target, out, input, reached⟩ :=
      code.invokeRight image back held mapped room fields bit selector
    have second := handler.fetchJoin state kept initial.abi active saved target out (by decide)
      input reached
    obtain ⟨a2, _, _, changed, current, caller, live, raw, one, next, data⟩ := second
    rw [Option.bind_some]
    cases lo : SourceOp.value (dispatchState st).registers (dispatchState st).banks
        k.ids.head? (r%128) with
    | none =>
      rw [lo] at one
      exact current.failBase handler.control handler.links caller
        (code.missingRight layout image next live one)
    | some ys =>
      rw [lo] at data one
      obtain ⟨_, low⟩ := data
      have := live.stack.top
      have kept := high.keep (a := a2) (fun j lo hi => changed j (by omega))
        (fun j area _ => changed j (by omega))
      have saved : readLE a2 1 (BaseOp.base t+1559) = (shift%128).toNat :=
        (read_same _ _ (fun j lo hi => (changed j (by omega)).trans (writes j (by omega)))).trans amount
      have sizes := code.lengths layout image next live mapped raw one kept.size low.size
      rw [Option.bind_some]
      by_cases long : 8 < xs.length ∨ 8 < ys.length
      · rw [if_pos long] at sizes
        rw [joinBitsOutput.split, if_pos (by omega)]
        exact current.failBase handler.control handler.links caller sizes
      rw [if_neg long] at sizes
      obtain ⟨_, active, retained, leftLen, rightLen, atWords⟩ := sizes
      exact handler.computeJoinBits words shiftCode store write current caller initial.abi mapped
        atWords active retained saved leftLen rightLen kept low (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
