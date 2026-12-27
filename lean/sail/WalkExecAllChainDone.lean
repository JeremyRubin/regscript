import WalkExecAllChainPay
import WalkExecAllHashState
import WalkExecAllHashWrite
import ExecHashChainReturn
import ExecHashVectorCall

/-! The external callback and the digest loop have the same return
  contract. Scratch includes the helper frame below rs_hash_op and
  ends before its first saved register. Only a successful computation
  supplies a value to the writer and records the rounds. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t : Registers} {s : Cpu} {m z a : RAM}
  {k : Scope} {lengths storage slots pos cursor start ret p : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {seed rest : Bytes} {b : UInt8} {idx stop width size : Nat}
  {svc : Link.Services} {effects : ReleaseControl.Effects State} {defs : List Routine}

def ChainScratch (v : Registers) (a m : RAM) :=
  ∀ j, j < HashOp.base v-128 ∨ HashOp.base v+1224 ≤ j → a j = m j

theorem ChainScratch.refl (v : Registers) (m : RAM) : ChainScratch v m m := fun _ _ => rfl

theorem ChainScratch.external (v : Registers) (m : RAM) :
    ChainScratch v (storeLE m 8 (HashOp.base v) (HashOp.base v+152)) m :=
  fun j away => store_outside _ _ _ _ _ (by omega)

theorem ChainScratch.output {xs : Bytes}
    (change : Link.outputRAM m (HashOp.base v+152) size xs a) (bound : size ≤ 32) :
    ChainScratch v a m :=
  fun j away => change.1 j (by omega)

theorem BaseHandler.chainDone
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : ChainReturnCode (loadLinked e.text 0) start)
    (vector : VectorCallCode (loadLinked e.text 0) start writer)
    (store : HashOp.WriteCode (loadLinked e.text 0) start)
    (write : StepWriter e lengths storage writer)
    (caller : SliceCaller e v (e.start+248) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (req : ChainRequest e.domain v w (e.start+248) z ret p parts.length idx stop width size
      (parts.flatten.length+width+size))
    (setup : ChainScratch v z m)
    (back : ret = start+314 ∧ Ready s t (ptr (start+314)) ∧ Covers s a e.domain ∨
      ret = start+324 ∧ ∃ n, Link.AtPC e.text e.domain s n (start+324) t a)
    (held : Restores w t) (same : ChainScratch v a z)
    (status : t 10 =
      (VM.chainRounds svc.context parts.flatten width size idx (stop - idx) seed).isSome.toNat)
    (value : ∀ xs, VM.chainRounds svc.context parts.flatten width size idx (stop - idx) seed = some xs →
      SourceOp.Borrow e.domain a (HashOp.base v+152) xs)
    (limit : parts.flatten.length+width+size ≤ 1024)
    (endBound : stop ≤ 255) (sizeBound : size ≤ 32) (initial : seed.length = size) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (chainOutput svc.context b stop width size (seed, idx, parts, st))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  let out := VM.chainRounds svc.context parts.flatten width size idx (stop - idx) seed
  have read (ok : out.isSome = true) :
      (out.getD []).length = size ∧ SourceOp.Borrow e.domain a (HashOp.base v+152) (out.getD []) := by
    have found : out = some (out.getD []) := by
      cases h : out
      · rw [h] at ok
        contradiction
      rfl
    exact ⟨chainRounds_size sizeBound initial found, value _ found⟩
  have entry := handler.ctrl.entry
  have machine := handler.machine abi ready.state.budget
  have := req.stack.top
  have := abi.sp
  have := entry.top
  have := entry.high
  have := entry.machine
  have := abi.machine
  have keep (i : Nat) (away : i < e.v 2-writerDepth ∨ e.v 2 ≤ i) : a i = m i :=
    (same i (by omega)).trans (setup i (by omega))
  have current := ready.scratch entry handler.space handler.arena handler.origin keep
  have after := caller.keep (a := a) (fun i region =>
    (same i (by omega)).trans (setup i (by omega)))
  have answer := code.result (ok := out.isSome) (xs := out.getD []) layout store vector.call
    handler.move.image req back held (fun j lo _ => same j (.inr lo)) status read
    machine.above (by have := machine.room; omega) machine.mapped limit endBound sizeBound
  unfold chainOutput
  dsimp only
  change ServiceRun _ _ _ (out.bind _) _
  cases result : out with
  | none =>
    rw [result] at answer
    exact Link.ThroughServices.done (handler.hashReject after current.kept answer)
  | some xs =>
    rw [result] at answer
    obtain ⟨_, target⟩ := answer
    rw [hashReceipt.machine abi.machine] at target
    let blocks := (stop - idx) * VM.blocks (parts.flatten.length+width+size)
    have charged := current.hashed handler (stop - idx) blocks
    have saved := after.keep (a := hashReceipt e.v a (stop - idx) blocks)
      (fun i region => hashReceipt.outside _ _ _ _ _ (by omega))
    have := chainRounds_size sizeBound initial result
    exact Run.services (charged.finishHashStack (offset := 152) (xs := xs)
      handler.control entry write saved layout store target (by omega) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
