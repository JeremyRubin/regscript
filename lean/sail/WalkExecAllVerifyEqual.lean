import WalkExecAllVerifyEqualLeft
import WalkExecAllVerifyEqualSelected
import WalkExecAllVerifyEqualModel

/-! The first source is resolved before reading the tagged field.
  The right span can name any live source or borrow the literal
  bytes directly from the program. -/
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

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.verifyEqual {rhs : ReleaseEqualFields.Right}
    (code : BaseOp.EqualRead (loadLinked e.text 0) sites.base sites.byte take sites.source)
    (compare : BaseOp.EqualCompare (loadLinked e.text 0) sites.base)
    (takeLeaf : Link.Leaf e.text take rsTakeBytes) (nonnull : e.caller 11 ≠ 0)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (rhs.wire++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b rhs.wire rest s w t q m (Batch.unitCost work) (calls+1))
    (invoke : BaseInvoke e.domain t u (e.start+356) (sites.base+259) (t 13) m)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u m) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (verifyEqualResult k.ids.head? b rhs (dispatchState st))
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+rhs.wire.length) rest) := by
  have entry := handler.ctrl.entry
  have left := handler.equalLeft code paid before initial invoke hit
  unfold verifyEqualResult
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? (b.toNat%16).toUInt8 with
  | none =>
    rw [value] at left
    have finish := handler.control.finish
    have status := baseStatus handler.links initial.caller left
    have failed := status.failed finish.status finish.image (by decide) (by decide)
    exact Link.ThroughMemory.done (paid.before.reject
      ⟨m, before.control.range, failed.free finish.status finish.exit finish.image⟩)
  | some xs =>
    rw [value] at left
    obtain ⟨p, r, _, _, same, live, one, packed, input, ptr, len, span, clear, apart, away,
      small, back⟩ := left
    obtain ⟨mapped, above, _, wire⟩ := initial.readerSpace entry handler.space
    have bound := initial.state.driver.bounds.2
    simp only [Scope.reader] at bound
    have := initial.state.driver.data.bytes.range
    have := initial.active.stack.top
    obtain ⟨mem, n, v, writes, tail, active, right⟩ :=
      BaseOp.EqualRead.run rhs code handler.links.leaf takeLeaf back live one packed mapped
        initial.header above initial.wire (by omega) (by omega) wire input
    have keep (i : Nat) (outside : i < BaseOp.base t ∨ t 2 ≤ i)
        (rd : i < t 11+16 ∨ t 11+24 ≤ i) : mem i = m i :=
      (writes i (by omega) (by omega) rd).trans (same i outside)
    obtain ⟨read, spills, current⟩ := initial.readState entry handler.space handler.arena
      handler.origin before paid keep tail
    have caller := initial.caller.keep spills
    have first : readLE mem 8 (BaseOp.base t+536) = p :=
      (read_same _ _ fun i lo hi => writes i (by omega) (by omega) (by omega)).trans ptr
    have size : readLE mem 8 (BaseOp.base t+544) = xs.length :=
      (read_same _ _ fun i lo hi => writes i (by omega) (by omega) (by omega)).trans len
    have x : SourceOp.Borrow e.domain mem p xs :=
      span.keep fun i lo hi => writes i (by omega) (by omega) (by omega)
    cases rhs with
    | selected sel narrow =>
      obtain ⟨target, out, args, next⟩ := right
      exact handler.equalSelected code compare paid current read caller initial.abi mapped
        active first size x clear apart small target out args next
    | literal len ys width =>
      obtain ⟨q, second, sizeY, y, lo, hi, limit, next⟩ := right
      have cy : SourceOp.MeterClear (t 10) q ys.length := by
        have := initial.state.outside.2
        rw [initial.abi.machine]
        unfold SourceOp.MeterClear
        omega
      exact handler.compareEqual compare paid current read caller initial.abi mapped next active
        first size second sizeY x y clear cy (by omega)

theorem BaseHandler.equal
    (code : BaseOp.EqualRead (loadLinked e.text 0) sites.base sites.byte take sites.source)
    (compare : BaseOp.EqualCompare (loadLinked e.text 0) sites.base)
    (takeLeaf : Link.Leaf e.text take rsTakeBytes) (nonnull : e.caller 11 ≠ 0)
    (model : VerifyEqualEffects effects) :
    BaseBody e (Cells e lengths storage) effects defs sites 12 := by
  intro k pos b args rest st s a z work calls cursor w t q m family _ paid before initial ready
  have scan : b ≠ 0xcf ∧ ReleaseEqualFields.frame b (args++rest) = some (.op args rest) := by
    cases initial.fields with
    | equal _ assigned read => exact ⟨assigned, read⟩
    | shared shared _ => unfold sharedFamily at shared; omega
    | _ => omega
  obtain ⟨rhs, rfl, step⟩ :=
    model.run k.ids pos b args rest (dispatchState st) family scan.1 scan.2 paid.data.2.clean
  rw [step]
  obtain ⟨_, _, invoke, hit⟩ := ready
  exact handler.verifyEqual code compare takeLeaf nonnull paid before initial invoke hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
