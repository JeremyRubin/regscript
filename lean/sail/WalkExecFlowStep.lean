import WalkExecFlowRun

/-! Lift a MOVE and the existing read-only steps into a common
  execution proof. Reads after a copy use the newly written file. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch Native.Execute

variable {s back : Cpu} {m a z : RAM} {work u : Work} {calls c : UInt32}
  {cur f : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat}
  {file final : Register → Bytes} {bs xs : Bytes} {b sel arg ord : UInt8}
  {cost ticks price n left depth : Nat} {out : Option FlowResult}
  {x : Prefix} {branch : BranchPrefix} {yes : Bool}

variable {e : FlowContext}

theorem FlowLive.copy
    (live : FlowLive e cur fs frames ids s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (head : cur.rest e.program = b::0x15::sel::bs)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (value : AssignValue e.width file ids.head? sel xs) :
    FlowRun e s m work calls (some ⟨copyFile file b xs, 1+VM.units xs.length, 1⟩)
      (FlowLive e (cur.afterAssign e.program) fs frames ids) := by
  have run := live.atOp.assign e.code e.move e.handler e.access.registers e.endPtr e.entry e.space
    e.arena e.gap e.apart deep live.regs live.idle family dst (by simp [ordinarySlot, live.clear])
    live.clear value head
  split at run
  · rename_i short
    obtain ⟨a, writes, failed⟩ := run
    exact .done ⟨a, writes.store, by simp only [FlowFinish, if_neg (Nat.not_le.mpr short)]; exact failed⟩
  rename_i funded
  apply Link.ThroughMoves.map run
  rintro t ⟨a, writes, walk, regs, idle⟩
  refine ⟨a, writes, ?_⟩
  simp only [FlowFinish, if_pos (Nat.le_of_not_gt funded)]
  exact live.stored writes walk regs idle

theorem FlowLive.metered
    (live : FlowLive e cur fs frames ids s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (level : ifs frames = depth) (head : cur.rest e.program = bs)
    (ops : MeteredRange (Tests.sources file e.banks) ids depth bs cost ticks) :
    FlowRun e s m work calls (some ⟨file, cost, ticks⟩)
      (FlowLive e {cur with pos := cur.len} fs frames ids) := by
  have run := ops.execute live.atOp e.code e.linked e.entry e.space.toPolicySpace deep level head
    (RangeInputs.sources e.entry e.blocks live.reads) (fun _ => live.idle)
  exact .charged run fun same done => live.control same done.1 (done.2 trivial)

theorem FlowLive.pair
    (live : FlowLive e cur fs frames ids s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth) (head : cur.rest e.program = b::arg::bs)
    (kind : IsReserved b) :
    FlowRun e s m work calls (some ⟨file, 1, 1⟩)
      (FlowLive e ((cur.afterId e.program).afterId e.program) fs frames ids) := by
  have run := live.atOp.reserved (track := True) e.code e.entry e.space.toPolicySpace
    deep head kind (fun _ => live.idle)
  exact .charged run fun same done => live.control same done.1 (done.2 trivial)

theorem FlowLive.verify {fee : Nat}
    (live : FlowLive e cur fs frames ids s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth) (head : cur.rest e.program = 0x52::sel::bs)
    (paid : (Tests.sources file e.banks).verify sel ids.head? = some fee) :
    FlowRun e s m work calls (some ⟨file, 1+fee, 1⟩)
      (FlowLive e ((cur.afterId e.program).afterId e.program) fs frames ids) := by
  have run := live.atOp.verify e.code e.blocks e.entry e.space.toPolicySpace deep head live.reads live.idle
  change verifyCost (SourceOp.value file e.banks ids.head? sel) = some fee at paid
  rw [paid] at run
  dsimp only at run
  exact .charged run fun same done => live.control same done.1 done.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
