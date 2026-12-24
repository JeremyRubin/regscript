import WalkExecAllPushWrites

/-! A successful push resumes the enclosing paid MOVE at the byte
  after the selector. Reconstruct the live boundary with the new
  banks and the receipt for both charges. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor slots : Nat} {st : State} {k : Scope}
  {s back : Cpu} {a m z r : RAM} {w t u : Registers} {work : Work} {calls : UInt32}
  {policy push ptr take reader operand source writer cell : Nat}
  {l : BatchId.Site} {xs rest : Bytes} {sel : UInt8} {banks : List ReleaseMachine.Bank}

def afterPush (st : State) (xs : Bytes) (banks : List ReleaseMachine.Bank) :=
  {chargedState st (1 + VM.units xs.length) 1 with banks := banks}

theorem Paid.acceptPush
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0xbf (0x15::sel::rest)
      st s a z work calls cursor w)
    (address : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (enough : VM.units xs.length ≤ (dispatchState st).remaining)
    (read : ReadStep e.v m a)
    (hit : MoveAtPush e.text e.domain s e.v w t u e.caller e.pc e.site e.owner e.start policy push
      m ptr xs)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr
      e.bytes (bodyCost (Batch.unitCost work) (VM.units xs.length)) (calls+1)
      (k.reader e.dir (pos+3) rest) [])
    (result : Batch.CallResult e.text e.domain back u (policy+842) r true)
    (same : PushWrites e (u 2) r m)
    (data : Cells e lengths storage (afterPush st xs banks) r) :
    e.live (invariant e (Cells e lengths storage)) k (pos+3) rest (afterPush st xs banks) back := by
  have sp := hit.stack
  have inner := hit.inner.sp
  unfold PolicyOp.base at inner
  have effect := code.effect
  rw [address] at effect
  have status := hit.returned effect linked result
    (fun i live => same.stack i (by omega) (by omega) (by omega))
    (fun i lo hi => same.stack i (by unfold PolicyOp.base at lo; omega) (by omega) (by omega))
  have loop := status.more code.driver.status code.driver.image
  have next := same.executed state
  have walk := loop.nested code.driver entry next (by simp)
  have depth : (k.reader e.dir (pos+3) rest).depth =
      (k.reader e.dir pos (0xbf::0x15::sel::rest)).depth := rfl
  obtain ⟨frames, idle⟩ := same.live (paid.before.walk.2.read entry read depth)
    (read.inactive entry paid.before.idle)
  have charge : bodyCost (Batch.unitCost work) (VM.units xs.length) =
      bodyCost work (1+VM.units xs.length) := bodyCost.add work 1 _
  rw [charge] at walk
  have cost : 1+VM.units xs.length ≤ st.remaining := by
    have := paid.funded
    have := paid.before.balance
    change VM.units xs.length ≤ st.remaining-1 at enough
    omega
  have counters := paid.before.words.charged (ticks := 1) paid.before.bound paid.before.balance.symm
    cost paid.before.walk.1.2.budget walk.2.budget (fun i lo hi =>
      (same.machine i (by omega) (by omega)).trans (read.range.store.machine
        (workspace := e.workspace) (width := e.width) arena entry lo (by omega)))
  have input := read.stream entry paid.before.stream
  have metaData := (paid.before.metadata.control entry read.range).keep
    (fun i lo hi => same.machine i (by omega) (by omega))
    (fun i relevant => same.stack i (by omega) (by omega) (by omega))
  have tail := (Scope.readByte (Scope.readByte (Scope.readByte paid.before.head).2).2).2
  refine ⟨r, bodyCost work (1+VM.units xs.length), calls+1, cursor, ?_, paid.data.1, data⟩
  exact {
    walk := ⟨walk, frames⟩
    root := paid.before.root
    bound := Nat.le_trans (Nat.sub_le _ _) paid.before.bound
    head := tail
    idle := idle
    stream := input.keep (fun k lo hi => same.machine k (by omega) (by omega))
    remaining := paid.before.remaining
    words := ⟨counters.spent, counters.remaining, counters.dispatched, counters.hashCalls,
      counters.hashBlocks⟩
    kept := fun i live away => (same.caller i live away).trans
      (paid.before.kept.store read.range.store i live away)
    metadata := metaData
  }

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
