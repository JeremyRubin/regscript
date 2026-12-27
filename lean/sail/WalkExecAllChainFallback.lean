import ExecHashChainCall
import ExecHashRoundsState
import WalkExecAllChainOperand
import WalkExecAllServiceView

/-! The helper's private frame fits below the CHAIN caller. Its output and
  two extra descriptors fit within the caller's locals, away from the seed,
  the prefix payloads and the installed service table. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v t : Registers} {s : Cpu} {m a : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc helper ret table p n : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {prior st : State} {parts : List Bytes}
  {seed rest : Bytes} {b : UInt8} {svc : Link.Services} {first stop width size total : Nat}

private theorem chainBounds
    (req : ChainRequest e.domain v t pc m ret p n first stop width size total) (count : n ≤ 62) :
    Rounds.base t = HashOp.base v-128 ∧ Rounds.last t+32 ≤ HashOp.base v+1224 := by
  unfold Rounds.base Rounds.last
  rw [req.sp,req.spans,req.count]
  omega

/-- Only the helper frame and the hash handler's own locals can change. -/
theorem chainStable
    (req : ChainRequest e.domain v t pc m ret p n first stop width size total) (count : n ≤ 62)
    (stable : Rounds.Stable t a m) :
    ∀ j, (j < HashOp.base v-128 ∨ HashOp.base v+1224 ≤ j) → a j = m j := by
  obtain ⟨low,high⟩ := chainBounds req count
  exact fun j away => stable j (by omega)

private theorem BaseHandler.roundsStack
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v v e.start b)
    (req : ChainRequest e.domain v t pc m ret p n first stop width size total)
    (hit : Link.AtPC e.text e.domain s fuel helper t m) :
    Rounds.Stack e.domain t ret := by
  have fits := PolicyOp.Size.AtWord.fits hit req.stack.fits fun i outside =>
    req.fixed i (by simp [volatile]; omega) (by omega) (by simp [HashOp.slots]; omega)
  have := handler.space.room
  have := abi.sp
  have := req.stack.top
  have := req.sp
  refine ⟨fits,req.link,by omega,?_⟩
  intro i lo hi
  unfold Rounds.base at lo hi
  exact handler.space.mapped i (by omega) (by omega)

theorem BaseHandler.chainSetup
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (descriptors : SegmentOp.Descriptors e.domain m (HashOp.base v+184) parts (SegmentValid e))
    (span : HashSpan e lengths storage prior v m 48 p seed)
    (services : ServiceTable e svc m table) (field : readLE m 8 (v 10+8) = table)
    (count : parts.length ≤ 62) (len : seed.length = size) (sizeBound : size ≤ 32)
    (low : 1 ≤ width) (high : width ≤ 8) (stopBound : stop ≤ 255) (order : first < stop)
    (req : ChainRequest e.domain v t pc m ret p parts.length first stop width size total)
    (machine : t 10 = v 10) (dest : t 28 = HashOp.base v+152)
    (hit : Link.AtPC e.text e.domain s fuel helper t m) :
    Rounds.Setup e.domain svc t ret table m parts seed := by
  have data := handler.machine abi ready.state.budget
  have top := req.stack.top
  have fits := req.stack.fits 2
  have := req.sp
  have := req.spans
  have := req.count
  have := req.len
  have := req.counter
  have := req.beginAt
  have := req.endAt
  have := abi.sp
  have := data.above
  obtain ⟨lower,upper⟩ := chainBounds req count
  have outside (q sz : Nat)
      (gap : q+sz ≤ e.v 2-execStackDepth ∨ e.v 2+10590 ≤ q) :
      Rounds.Outside t q sz := by unfold Rounds.Outside; omega
  refine ⟨handler.roundsStack abi req hit, by omega, by omega, ?_, by omega,
    by omega, by omega, by omega, by omega, req.count, by omega, by omega, ?_,
    by rw [machine]; exact data.mapped, by rw [machine]; exact data.room, by omega,
    by rw [machine]; exact field, services.mapped, services.room, ?_, services.user,
    services.digest, by rw [req.seed]; exact span.borrow, by omega, ?_, ?_⟩
  · exact fun i lo hi => req.stack.mapped i (by omega) (by omega)
  · exact fun i lo hi => req.stack.mapped i (by omega) (by omega)
  · have startSafe := (services.safe table (by omega)).1.stack
    have endSafe := (services.safe (table+71) (by omega)).1.stack
    exact outside _ _ (by omega)
  · rw [req.seed]
    exact outside _ _ span.valid.1
  intro j bs found
  obtain ⟨q,ptr,size,borrow,_,valid⟩ := descriptors j bs found
  rw [req.spans]
  exact ⟨q,ptr,size,borrow,outside _ _ valid.1⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
