import WalkExecFlowVisits
import WalkExecFlowStep
import WalkExecMoveMissing

/-! Execute the selected path against the linked walker. Each
  continuation takes the state returned by the preceding memory calls. -/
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

private theorem endAssign (cur : Suspended) (program : Bytes) :
    {cur.afterAssign program with pos := (cur.afterAssign program).len} =
      {cur with pos := cur.len} := by rfl

theorem Flow.execute
    (ops : Flow e.width e.banks ids depth file bs out)
    (live : FlowLive e cur fs frames ids s m work calls file)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (level : ifs frames = depth) (head : cur.rest e.program = bs) :
    FlowRun e s m work calls out (FlowLive e {cur with pos := cur.len} fs frames ids) := by
  induction ops generalizing s m work calls cur frames with
  | metered paid => exact live.metered deep level head paid
  | rejected failed =>
    exact .rejected (failed.execute live.atOp e.code e.linked e.blocks e.entry e.space.toPolicySpace
      deep level head live.reads live.idle)
  | @pair ids depth file op arg bs out kind _ tail =>
    apply (live.pair deep head kind).bind (out := out)
    intro t a w c after
    have run := tail after deep level (Suspended.rest_after (Suspended.rest_after head))
    exact run
  | @verify ids depth file sel bs fee out paid _ tail =>
    apply (live.verify deep head paid).bind (out := out)
    intro t a w c after
    have run := tail after deep level (Suspended.rest_after (Suspended.rest_after head))
    exact run
  | @copy ids depth file b sel xs bs out family dst value _ tail =>
    apply (live.copy deep head family dst value).bind (out := out)
    intro t a w c after
    have run := tail after deep level (Suspended.rest_assign head)
    rw [endAssign] at run
    exact run
  | missing family _ absent =>
    exact .rejected (live.atOp.missingMove e.code e.move e.handler e.access e.entry e.space
      live.reads live.idle family absent head)
  | @branch ids depth file sel bs x yes next cost ticks out room read selected _ _ arm tail =>
    obtain ⟨inside, suffix, valid⟩ := live.atOp.1.2.driver.branchSlices (yes := yes) head read
    rw [← flowCharge.add]
    apply (live.branchStart deep (by omega) head read selected).bind
    intro t a w c entered
    apply (arm entered (fun f h => Nat.lt_succ_of_lt (deep f h))
      (by simpa [ifs, branchFrame, Conditional.continuation] using level) inside).bind
    intro u z v d after
    obtain ⟨_, change, ready⟩ := after.branchEnd (cur := cur) (branch := x) (yes := yes) deep valid
    exact (tail (cur := cur.branchTail x) ready deep level suffix).prepend change
  | @branchStopped ids depth file sel bs x yes room read selected _ arm =>
    obtain ⟨inside, _⟩ := live.atOp.1.2.driver.branchSlices (yes := yes) head read
    apply (live.branchStart deep (by omega) head read selected).bind (out := none)
    intro t a w c entered
    exact (arm entered (fun f h => Nat.lt_succ_of_lt (deep f h))
      (by simpa [ifs, branchFrame, Conditional.continuation] using level) inside).abort
  | @loop ids depth bs x files fees dispatches out room parsed positive _ _ body tail =>
    obtain ⟨inside, suffix, valid⟩ := live.atOp.1.2.driver.repeatSlices head parsed
    rw [← flowCharge.add]
    apply (live.repeatStart room head parsed positive).bind
    intro t a w c entered
    rw [visitTotal.last, visitTotal.last, ← flowCharge.add]
    apply FlowLive.rewinds (ord := 0) (files := files) (fees := fees) (dispatches := dispatches)
      (cur := cur) (x := x) (target := x.last.toNat) (skip := x.last.toNat)
      entered positive (by omega) (by simp) (by simp)
    · intro u z v d left i earlier active
      exact body i (by omega) active (fun f h => Nat.lt_succ_of_lt (deep f h))
        (by simpa [ifs, repeatFrame] using level) inside
    intro u z v d active
    rw [Nat.sub_self] at active
    apply (body x.last.toNat (by omega) active (fun f h => Nat.lt_succ_of_lt (deep f h))
      (by simpa [ifs, repeatFrame] using level) inside).bind
    intro back mem budget count after
    have leave := after.repeatLeave (cur := cur) (x := x) (ord := x.last) deep valid
    have run := leave.bind (out := out) (q := FlowLive e {cur with pos := cur.len} fs frames ids)
      (fun ready => tail (cur := cur.repeatTail x) ready deep level suffix)
    rw [flowCharge.zero] at run
    exact run
  | @loopStopped ids depth bs x bad files fees dispatches room parsed positive bound _ _ body stop =>
    obtain ⟨inside, _⟩ := live.atOp.1.2.driver.repeatSlices head parsed
    apply (live.repeatStart room head parsed positive).bind (out := none)
    intro t a w c entered
    apply FlowLive.rewinds (ord := 0) (files := files) (fees := fees) (dispatches := dispatches)
      (cur := cur) (x := x) (target := bad) (skip := bad) (out := none)
      entered positive bound (by simp) (by simp)
    · intro u z v d left i earlier active
      exact body i earlier active (fun f h => Nat.lt_succ_of_lt (deep f h))
        (by simpa [ifs, repeatFrame] using level) inside
    intro u z v d active
    exact (stop active (fun f h => Nat.lt_succ_of_lt (deep f h))
      (by simpa [ifs, repeatFrame] using level) inside).abort

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
