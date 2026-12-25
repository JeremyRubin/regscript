import WalkExecAllChainRead
import ExecHashChainFee

/-! The setup charge applies even to an empty interval. Only the
  nonempty branch enters a host call or the fallback loop. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

variable {svc : Link.Services} {packed endByte : UInt8}
  {out : Option (Bytes × Nat × List Bytes × State)}

def chainCharge (xs : Bytes) (idx stop width size : Nat) (parts : List Bytes) (st : State) :=
  let pre := parts.flatten.length
  let cost := Compute.chain pre parts.length width size (stop - idx)
  if parts.length ≤ 62 ∧ pre+width+size ≤ 1024 ∧ xs.length = size ∧ idx ≤ stop then
    if cost ≤ st.remaining then
      some (xs, idx, parts, {st with remaining := st.remaining-cost})
    else none
  else none

def chainOutput (ctx : VM.Context) (b : UInt8) (stop width size : Nat)
    (value : Bytes × Nat × List Bytes × State) : Option State :=
  let (xs, idx, parts, st) := value
  let rounds := stop - idx
  (VM.chainRounds ctx parts.flatten width size idx rounds xs).bind fun result =>
    writeValue {st with
      hashCalls := st.hashCalls+rounds
      hashBlocks := st.hashBlocks+rounds*VM.blocks (parts.flatten.length+width+size)} b result

theorem chainWrite.charge (ctx : VM.Context) (b : UInt8) (xs : Bytes)
    (idx stop width size : Nat) (parts : List Bytes) (st : State) :
    chainWrite ctx b xs idx stop width size parts st =
      (chainCharge xs idx stop width size parts st).bind (chainOutput ctx b stop width size) := by
  unfold chainWrite chainCharge
  dsimp only
  split
  · split <;> rfl
  rfl

def ChainPaid (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (b : UInt8) (prior : State) (calls : UInt32) (cursor start stop width size : Nat) :
    Option (Bytes × Nat × List Bytes × State) → Prop
  | none => e.result none s
  | some (xs, idx, parts, st) =>
    ∃ v w m work fuel p,
      SliceCaller e v (e.start+356) b m ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos rest st m work calls cursor ∧
      SegmentOp.Descriptors e.domain m (HashOp.base v+168) parts (SegmentValid e) ∧
      HashSpan e lengths storage prior v m 32 p xs ∧
      (parts.length ≤ 62 ∧ parts.flatten.length+width+size ≤ 1024 ∧ xs.length = size ∧
        idx ≤ stop) ∧
      ChainArgs e.domain v w (e.start+356) m parts.length idx stop width size
        (parts.flatten.length+width+size) ∧
      (idx = stop → w 12 = p) ∧
      Link.AtPC e.text e.domain s fuel (if idx = stop then start+512 else start+333) w m

theorem BaseHandler.payChain
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : ChainFeeCode (loadLinked e.text 0) start)
    (input : ChainPrefix e s lengths storage k pos rest b st calls cursor start endByte packed out) :
    let width := 1+packed.toNat/32
    let size := 1+packed.toNat%32
    ChainPaid e s lengths storage k pos rest b st calls cursor start endByte.toNat width size
      (out.bind fun (xs, idx, parts, after) => chainCharge xs idx endByte.toNat width size parts after) := by
  cases out with
  | none => exact input
  | some value =>
    obtain ⟨xs, idx, parts, after⟩ := value
    obtain ⟨v, u, w, m, a, work, _, p, caller, abi, slots, current, active, ok, first,
      count, stopAt, flags, span, hit⟩ := input
    have table := current.table
    rw [slots.buffer] at table
    have budget := current.ready.state.budget
    have result := code.charge (packed := packed) (stop := endByte) layout handler.move.image
      hit active ok (handler.machine abi budget) count current.bound table flags span.size
      stopAt first span.ptr
    rw [budget.balance.symm.trans current.ready.words.remaining] at result
    simp only [Option.bind_some, chainCharge]
    dsimp only at result
    split
    · rename_i valid
      rw [if_pos valid] at result
      split
      · rename_i enough
        rw [if_pos enough] at result
        obtain ⟨t, _, frame, zero, step⟩ := result
        have paid := current.debit handler slots.toSegmentArgs enough
        let cost := Compute.chain parts.flatten.length parts.length (1+packed.toNat/32)
          (1+packed.toNat%32) (endByte.toNat - idx)
        have same : receipt u m (bodyCost work cost) = receipt v m (bodyCost work cost) := by
          unfold receipt
          rw [slots.machine, abi.machine]
        rw [same] at paid
        have saved := paid.table
        rw [slots.buffer] at saved
        have := abi.machine
        have := abi.sp
        have := active.stack.top
        have entry := handler.ctrl.entry
        have meter : MeterWrites e.v (receipt v m (bodyCost work cost)) m :=
          fun i away => receipt_outside _ _ _ _ (by omega)
        exact ⟨v, t, _, _, _, p, caller.keep (meter.spills entry), abi, paid.ready, saved,
          span.keep (fun i lo hi => meter.stack entry i (by omega))
            (span.valid.keep fun i _ away => receipt_outside _ _ _ _ (by omega)),
          valid, frame, zero, step⟩
      · rename_i short
        rw [if_neg short] at result
        exact handler.hashReject caller current.ready.kept result
    · rename_i invalid
      rw [if_neg invalid] at result
      exact handler.hashReject caller current.ready.kept result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
