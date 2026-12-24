import WalkExecFlowContext

/-! Compose ranges across imported copies. Failure keeps the writes
  already performed, while success continues at the actual returned
  CPU with the final registers and the updated work words. -/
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

abbrev FlowPost := Cpu → RAM → Work → UInt32 → (Register → Bytes) → Prop

def FlowFinish (e : FlowContext) (s : Cpu) (m : RAM) (work : Work) (calls : UInt32)
    (out : Option FlowResult) (post : FlowPost) :=
  match out with
  | none => ThroughFree e.text e.domain s e.v e.caller e.pc m e.site e.owner false
  | some r =>
    if r.cost ≤ work.remaining.toNat then
      post s m (bodyCost work r.cost) (calls+r.ticks.toUInt32) r.file
    else ThroughFree e.text e.domain s e.v e.caller e.pc m e.site e.owner false

def FlowRun (e : FlowContext) (s : Cpu) (m : RAM) (work : Work) (calls : UInt32)
    (out : Option FlowResult) (post : FlowPost) :=
  Link.ThroughMoves e.text e.domain (fun back => ∃ a,
    StoreWrites e.v e.workspace e.width a m ∧ FlowFinish e back a work calls out post) s

variable {p q : FlowPost}

theorem flowCharge.add (cost ticks fee count : Nat) (out : Option FlowResult) :
    flowCharge cost ticks (flowCharge fee count out) =
      flowCharge (cost+fee) (ticks+count) out := by
  cases out <;> simp [flowCharge, Nat.add_assoc]

theorem FlowRun.bind (run : FlowRun e s m work calls (some ⟨file, cost, ticks⟩) p)
    (next : ∀ {cpu z w d}, p cpu z w d file → FlowRun e cpu z w d out q) :
    FlowRun e s m work calls (flowCharge cost ticks out) q := by
  apply Link.ThroughMoves.bind run
  rintro t ⟨a, first, done⟩
  simp only [FlowFinish] at done
  split at done
  · rename_i paid
    apply Link.ThroughMoves.map (next done)
    rintro cpu ⟨z, rest, result⟩
    refine ⟨z, rest.trans first, ?_⟩
    cases out with
    | none => exact result
    | some r =>
      have fits : r.cost ≤ (bodyCost work cost).remaining.toNat ↔
          cost+r.cost ≤ work.remaining.toNat := by
        rw [bodyCost.remaining paid]
        omega
      simp only [FlowFinish, fits, bodyCost.add, UInt32.add_assoc] at result
      simp only [FlowFinish, flowCharge, Option.map_some,
        show (ticks+r.ticks).toUInt32 = ticks.toUInt32+r.ticks.toUInt32 from UInt32.ofNat_add _ _]
      exact result
  rename_i short
  refine .done ⟨a, first, ?_⟩
  cases out with
  | none => exact done
  | some r =>
    simp only [FlowFinish, flowCharge, Option.map_some, if_neg (show ¬cost+r.cost ≤ work.remaining.toNat by omega)]
    exact done

theorem FlowRun.abort (run : FlowRun e s m work calls none p) :
    FlowRun e s m work calls none q := by
  apply Link.ThroughMoves.map run
  rintro cpu ⟨a, change, result⟩
  exact ⟨a, change, result⟩

theorem FlowRun.prepend (run : FlowRun e s a work calls out p) (change : ControlWrites e.v a m) :
    FlowRun e s m work calls out p := by
  apply Link.ThroughMoves.map run
  rintro cpu ⟨z, same, result⟩
  exact ⟨z, same.trans change.range.store, result⟩

theorem FlowRun.control (change : ControlWrites e.v a m) (done : p s a work calls file) :
    FlowRun e s m work calls (some ⟨file, 0, 0⟩) p := by
  refine .done ⟨a, change.range.store, ?_⟩
  simpa [FlowFinish, bodyCost] using done

theorem FlowRun.rejected (failure : FailedRange e.text e.domain s e.v e.caller e.pc m e.site e.owner) :
    FlowRun e s m work calls none p := by
  obtain ⟨z, writes, failed⟩ := failure
  exact .done ⟨z, writes.store, failed⟩

theorem FlowRun.charged {before : RAM → Work → UInt32 → Prop}
    (run : ChargedRun e.text e.domain s e.v e.caller e.pc m e.site e.owner
      work calls cost ticks before)
    (keep : ∀ {a w c}, RangeWrites e.v a m → before a w c → p s a w c file) :
    FlowRun e s m work calls (some ⟨file, cost, ticks⟩) p := by
  apply Link.ThroughMoves.done
  unfold ChargedRun at run
  split at run
  · rename_i paid
    obtain ⟨a, writes, done⟩ := run
    exact ⟨a, writes.store, by simp only [FlowFinish, if_pos paid]; exact keep writes done⟩
  rename_i short
  obtain ⟨a, writes, failed⟩ := run
  exact ⟨a, writes.store, by simp only [FlowFinish, if_neg short]; exact failed⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
