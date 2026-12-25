import WalkExecFlowRun

/-! Keep register writes across the IF and REPEAT frame operations.
  The loop flag and ordinal reflect the resumed frame. -/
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

theorem FlowLive.branchStart (live : FlowLive e cur fs frames ids s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth) (room : ifs frames < 32)
    (head : cur.rest e.program = 0x53::sel::bs) (read : branch.Read bs)
    (selected : (Tests.sources file e.banks).branch sel ids.head? = some yes) :
    FlowRun e s m work calls (some ⟨file, 1, 1⟩)
      (FlowLive e (cur.branchArm branch yes) fs (branchFrame cur branch::frames) ids) := by
  have run := live.atOp.branchStart (track := True) e.code e.linked e.entry
    (fun f h => Nat.le_of_lt (deep f h)) room head read
    (ExactReads.defined (OperandReads.conditions live.reads e.entry)) selected (fun _ => live.idle)
  exact .charged run fun same done => live.control same done.1 (done.2 trivial)

theorem FlowLive.branchEnd
    (live : FlowLive e (cur.armEnd branch yes) fs (branchFrame cur branch::frames) ids
      s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (valid : (cur.branchTail branch).valid e.program) :
    ∃ a, ControlWrites e.v a m ∧
      FlowLive e (cur.branchTail branch) fs frames ids s a work calls file := by
  obtain ⟨a, same, walk, keep⟩ :=
    AtRange.branchEnd (cur := cur) (x := branch) (yes := yes) live.atOp e.code e.entry deep valid
  exact ⟨a, same, live.control same.range walk (keep live.idle)⟩

theorem FlowLive.repeatStart (live : FlowLive e cur fs frames ids s m work calls file)
    (room : ids.length < 4) (head : cur.rest e.program = 0x50::bs)
    (parsed : readLoop bs = some x) (positive : x.width.toNat ≠ 0) :
    FlowRun e s m work calls (some ⟨file, VM.units x.width.toNat+1, 1⟩)
      (FlowLive e (cur.repeatBody x) fs (repeatFrame cur x ids x.last.toNat::frames) (0::ids)) := by
  have run := live.atOp.repeatStart e.code e.entry room head parsed positive
  exact .charged run fun same done => live.control same done (.cons _ _ _ _)

theorem FlowLive.repeatRewind
    (live : FlowLive e (cur.bodyEnd x) fs (repeatFrame cur x ids (left+1)::frames) (ord.toNat::ids)
      s m work calls file) (positive : x.width.toNat ≠ 0) :
    ∃ a, ControlWrites e.v a m ∧ FlowLive e (cur.repeatBody x) fs
      (repeatFrame cur x ids left::frames) ((ord+1).toNat::ids) s a work calls file := by
  obtain ⟨a, same, walk, data⟩ := live.atOp.1.repeatRewind e.code.resume e.code.driver
    e.entry live.atOp.2 positive
  exact ⟨a, same, live.control same.range ⟨walk, data⟩ (.cons _ _ _ _)⟩

theorem FlowLive.repeatLeave
    (live : FlowLive e (cur.bodyEnd x) fs (repeatFrame cur x ids 0::frames) (ord.toNat::ids)
      s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (valid : (cur.repeatTail x).valid e.program) :
    FlowRun e s m work calls (some ⟨file, 0, 0⟩) (FlowLive e (cur.repeatTail x) fs frames ids) := by
  obtain ⟨a, same, loop, state, data, leave⟩ := live.atOp.1.repeatLeave e.code.resume e.code.driver
    e.entry live.atOp.2 valid
  exact .control same (live.control same.range ⟨loop.nested e.code.driver e.entry state deep, data⟩
    (leave live.idle))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
