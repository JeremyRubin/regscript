import WalkExecAllBaseSource
import WalkExecAllBaseMemory
import ExecVerifyEqualRead

/-! VERIFY_EQUAL takes its first source from the header nibble. The
  descriptor occupies the upper scratch slot so that parsing the right
  operand preserves both the pointer and its length. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t q u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {rest : Bytes} {rhs : ReleaseEqualFields.Right}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}

theorem BaseHandler.equalLeft
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : BaseOp.EqualRead (loadLinked e.text 0) sites.base sites.byte take sites.source)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (rhs.wire++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b rhs.wire rest s w t q m (Batch.unitCost work) (calls+1))
    (invoke : BaseInvoke e.domain t u (e.start+356) (sites.base+259) (t 13) m)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    match SourceOp.value (dispatchState st).registers (dispatchState st).banks
        k.ids.head? (b.toNat%16).toUInt8 with
    | none => PolicyOp.Answer e.text e.domain s t (e.start+356) m false
    | some xs => ∃ p r v n, (∀ i, i < BaseOp.base t ∨ t 2 ≤ i → r i = m i) ∧
        BaseOp.EqualActive e.domain t v (e.start+356) r ∧ v 10 = 1 ∧
        BaseOp.Packed e.domain t r ∧
        OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) (pos+1+(rhs.wire++rest).length)
          r (rhs.wire++rest) ∧
        readLE r 8 (BaseOp.base t+536) = p ∧ readLE r 8 (BaseOp.base t+544) = xs.length ∧
        SourceOp.Borrow e.domain r p xs ∧ SourceOp.MeterClear (t 10) p xs.length ∧
        (p+xs.length ≤ BaseOp.base t ∨ t 2 ≤ p) ∧
        (p+xs.length ≤ t 11 ∨ t 11+24 ≤ p) ∧ xs.length ≤ 520 ∧
        Link.AtPC e.text e.domain s n (sites.base+259) v r := by
  have entry := handler.ctrl.entry
  have read : ReadStep e.v m a := fun i area => before i (by omega)
  have cells : Cells e lengths storage (dispatchState st) m :=
    handler.ctrl.keep (cost := 1) (ticks := 1) paid.data.2 read.range
      (by rw [← paid.before.balance]; have := paid.funded; omega)
  have ordinal := (before.ordinal entry).trans (paid.before.walk.2.ordinal paid.before.idle)
  obtain ⟨_, above, room, apart⟩ := initial.readerSpace entry handler.space
  have := invoke.stack.top
  have := invoke.stack.fits 2
  have := invoke.buffer
  have input : SourceOp.Args u (sites.base+259) (b.toNat%16).toUInt8 := by
    refine ⟨invoke.link, by rw [← invoke.link]; exact invoke.fits hit 1,
      ?_, by rw [invoke.state]; exact room, by omega⟩
    rw [invoke.input, initial.abi.dst, UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)]
  have src := handler.source cells initial.state ordinal initial.abi invoke.state (by omega) input hit
  have active {v : Registers} {r : RAM} (regs : Preserved u v)
      (same : ∀ i, BaseOp.base t+1584 ≤ i → i < t 2 → r i = m i) :
      BaseOp.EqualActive e.domain t v (e.start+356) r :=
    ⟨invoke.toFrame.keep regs same, (regs 8 rfl).trans invoke.machine,
      (regs 18 rfl).trans invoke.reader⟩
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? (b.toNat%16).toUInt8 with
  | none =>
    rw [value] at src
    obtain ⟨_, _, regs, zero, back⟩ := src
    exact code.missing handler.links.entry.toLayout handler.move.image back
      (active regs (fun _ _ _ => rfl)) zero
  | some xs =>
    rw [value] at src
    obtain ⟨p, _, ⟨n, v, regs, one, back⟩, borrow, clear, away, safe, small⟩ := src
    rw [invoke.state] at clear
    let r := SourceOp.output u p xs.length m
    have same (i : Nat) (outside : i < BaseOp.base t ∨ t 2 ≤ i) : r i = m i :=
      SourceOp.output.keep (by omega)
    have := borrow.room
    have fields := SourceOp.output.fields (v := u) (m := m)
      (by omega : p < 2^64) (by omega : xs.length < 2^64)
    rw [invoke.buffer] at fields
    have := (handler.machine initial.abi initial.state.budget).above
    refine ⟨p, r, v, n, same, active regs ?_, one, ⟨room, initial.packed.mapped, ?_⟩,
      initial.input.keep ?_, fields.1, fields.2, borrow, clear, away, safe, small, back⟩
    · exact fun i lo _ => SourceOp.output.keep (by omega)
    · exact fun eq => initial.packed.pool
        ((read_same _ _ (fun i lo hi => same i (by omega))).symm.trans eq)
    exact fun i live => same i (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
