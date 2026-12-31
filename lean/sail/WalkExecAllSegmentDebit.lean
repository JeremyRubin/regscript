import WalkExecAllSegmentState

/-! The two segment fees preserve the reader, the saved return words
  and all borrowed source bytes. A scratch word may only be stored
  outside the descriptor prefix that is still live. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m a : RAM} {k : Scope}
  {lengths storage slots pos cursor cost p : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {parts : List Bytes} {rest : Bytes}

theorem SegmentState.machine
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (args : SegmentArgs e v) :
    PolicyOp.VerifyMachine e.domain v m work := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have := args.machine
  have := args.above
  have := args.hi
  have budget := current.ready.state.budget
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [args.machine]; exact budget.spent, by rw [args.machine]; exact budget.balance⟩
  rw [args.machine, budget.pool]
  unfold poolBase
  omega

theorem SegmentState.debit
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (args : SegmentArgs e v) (enough : cost ≤ st.remaining) :
    SegmentState e v lengths storage k pos rest {st with remaining := st.remaining-cost}
      (receipt v m (bodyCost work cost)) a (bodyCost work cost) calls cursor parts := by
  have entry := handler.ctrl.entry
  have ready := current.ready
  have meter : MeterWrites e.v (receipt v m (bodyCost work cost)) m :=
    fun i away => receipt_outside _ _ _ _ (by rw [args.machine]; omega)
  have read : ReadStep e.v (receipt v m (bodyCost work cost)) m :=
    fun i _ _ outside => meter i outside
  have budget := ready.state.budget.receipt args.machine (bodyCost work cost)
  have balance := ready.words.remaining.symm.trans ready.state.budget.balance
  have words := ready.words.charged (ticks := 0) ready.bound balance enough ready.state.budget
    (by simpa using budget) (read.range.hash entry)
  refine ⟨⟨?_, ready.frames.read entry read rfl, ready.root, ready.head,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining,
    Nat.le_trans (Nat.sub_le _ _) ready.bound, words, ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) ready.cells read.range enough⟩,
    fun i region => Eq.trans ?_ (current.saved i region),
    current.bound, ?_⟩
  · apply readArgs (args := []) ready.state entry handler.origin handler.space read budget
    exact (read_same _ _ fun i lo hi => meter.stack entry i (by omega)).trans
      ready.state.driver.current.position
  · by_cases low : i < e.v 2+22576
    · exact meter.stack entry i low
    exact receipt_outside _ _ _ _ (by rw [args.machine]; omega)
  have := args.hi
  have := current.bound
  exact current.table.keep (fun i lo hi => meter.stack entry i (by omega))
    (fun _ _ valid => valid.keep (fun i _ away =>
      receipt_outside _ _ _ _ (by rw [args.machine]; exact away)))

theorem SegmentState.store
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (args : SegmentArgs e v)
    (lo : e.v 2-writerDepth ≤ p) (hi : p+8+144 ≤ e.v 2)
    (target : p+8 ≤ v 2 ∨ p = v 13) (n : Nat) :
    SegmentState e v lengths storage k pos rest st (storeLE m 8 p n) a work calls cursor parts := by
  have same (i : Nat) (outside : i < e.v 2-writerDepth ∨ e.v 2 ≤ i) :
      storeLE m 8 p n i = m i := store_outside _ _ _ _ _ (by omega)
  have ready := current.ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin same
  have := args.above
  have := args.apart
  have := current.bound
  refine ⟨ready, fun i region =>
    (store_outside _ _ _ _ _ (by omega)).trans (current.saved i region), current.bound, ?_⟩
  exact current.table.keep (fun i begin endAt => store_outside _ _ _ _ _ (by omega))
    (fun _ _ valid => valid.keep (fun i region _ => same i (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
