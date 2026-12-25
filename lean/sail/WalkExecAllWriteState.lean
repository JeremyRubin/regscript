import WalkExecAllValueWriter

/-! The reader and receipt already point to the next instruction
  while a handler writes its results. A second write starts from the
  first result's cells and RAM, without paying for another dispatch. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge Native.Execute

structure WriteState (e : Main) (lengths storage : Nat) (k : Scope) (pos : Nat) (rest : Bytes)
    (st : State) (m : RAM) (work : Work) (calls : UInt32) (cursor : Nat) : Prop where
  state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
    e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) e.activation.stack
  frames : LiveFrames e.v m (k.reader e.activation e.dir pos rest) (k.saved e.activation) k.ids
  root : k.aligned e.activation
  head : (k.reader e.activation e.dir pos rest).rest e.program = rest
  idle : Inactive e.v m k.ids
  stream : StreamCounters e.v m e.length cursor
  remaining : LiveStream e cursor st.stream
  bound : st.remaining ≤ e.budget.remaining.toNat
  words : ResultWords e.v e.initial e.budget st m
  kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m
  metadata : Metadata e m st.curve st.cache
  backed : k.backed e
  cells : Cells e lengths storage st m

def WriteOutcome (e : Main) (lengths storage : Nat) (k : Scope) (pos : Nat) (rest : Bytes)
    (work : Work) (calls : UInt32) (cursor : Nat) (u : Registers) (pc : Nat) (m : RAM)
    (out : Option State) (back : Cpu) :=
  ∃ r, Batch.CallResult e.text e.domain back u pc r out.isSome ∧ WalkSpills e.v r m ∧
    (∀ i, u 2 ≤ i → i < e.v 2 → r i = m i) ∧
    match out with
    | none => CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial r
    | some next => WriteState e lengths storage k pos rest next r work calls cursor

def StepWriter (e : Main) (lengths storage writer : Nat) :=
  ∀ {k pos rest st m work calls cursor s u pc b p xs},
    WriteState e lengths storage k pos rest st m work calls cursor →
    WriteCall e s u m writer pc (b.toNat%16) p xs →
    (e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2) →
    WriterSource e u p xs → xs.length ≤ 520 →
    Link.ThroughMemory e.text e.domain
      (WriteOutcome e lengths storage k pos rest work calls cursor u pc m (writeValue st b xs)) s

variable {e : Main} {lengths storage pos cursor policy take reader pc : Nat} {k : Scope}
  {work : Work} {calls : UInt32} {rest : Bytes} {u : Registers} {m : RAM}
  {s : Cpu} {l : BatchId.Site} {out : Option State}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteOutcome.reject
    (result : WriteOutcome e lengths storage k pos rest work calls cursor u pc m none s)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (resume : ∀ {r}, Batch.CallResult e.text e.domain s u pc r false →
      WalkSpills e.v r m → (∀ i, u 2 ≤ i → i < e.v 2 → r i = m i) →
      AtStatus e.text e.domain s e.v e.caller e.pc r e.site e.owner (stepStatus 0)) :
    e.result none s := by
  obtain ⟨r, call, spills, same, kept⟩ := result
  have status := resume call spills same
  have failed := status.failed code.finish.status code.finish.image (by decide) (by decide)
  exact ⟨r, failed.free code.finish.status code.finish.exit code.finish.image, kept, by simp⟩

theorem WriteOutcome.finish
    (result : Link.ThroughMemory e.text e.domain
      (WriteOutcome e lengths storage k pos rest work calls cursor u pc m out) s)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (resume : WriteReturn e u m pc) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s out
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  apply Link.ThroughMemory.map result
  intro back outcome
  cases out with
  | none => exact outcome.reject code (fun result => resume result)
  | some st =>
    obtain ⟨r, call, spills, same, ready⟩ := outcome
    have status := resume call spills same
    change WriteState e lengths storage k pos rest st r work calls cursor at ready
    have loop := status.more code.driver.status code.driver.image
    have walk := loop.cursor code.driver entry ready.state
    exact ⟨r, work, calls, cursor, ⟨⟨walk, ready.frames⟩, ready.root, ready.bound, ready.head,
      ready.idle, ready.stream, ready.remaining, ready.words, ready.kept, ready.metadata⟩,
      ready.backed, ready.cells⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
