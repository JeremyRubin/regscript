import WalkExecAllBankEditFinish

/-! PUSHFRONT writes logical slot zero after moving first. On a
  successful store the count increases and all old values shift by
  one logical position while retaining their physical slots. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
variable {k : Scope} {pos cursor pc fuel start entry store ret fwd age reg : Nat}
  {s back : Cpu} {v u w : Registers} {rest : Bytes} {work : Work} {calls : UInt32}
  {op : UInt8} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteState.frontSlot
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.EditCode (loadLinked e.text 0) start entry store)
    (caller : SliceCaller e v pc op m) (found : st.banks[id]? = some bank)
    (paid : EditPaid e v w pc m id true 0 p xs.length)
    (hit : Link.AtPC e.text e.domain s fuel (start+382) w m)
    (free : bank.values.length < bank.shape.capacity)
    (source : SourceOp.Borrow e.domain m p xs) (region : CellRegion e p xs) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (if bank.shape.accepts xs then some (BankSemantics.updated st id bank
        (xs::bank.values)) else none)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  obtain ⟨b,first,row,decl⟩ := ready.cells.rows.row id bank found
  have := row.row.room
  have := caller.sp
  let loc := poolBase e.v+24 * id
  have separate : v 2 ≤ loc := by unfold loc poolBase; omega
  obtain ⟨u,call,descriptor⟩ := code.front.callStore handler.move.image hit paid.toFrame paid.pool (by omega)
    paid.descriptor separate row.row paid.ptr paid.length
  rw [row.capacity] at free
  have plan := BankIndices.pushFront row.row.cursor free xs
  let next := BankOp.previous first b.capacity
  have inside : next < b.capacity := plan.1
  let z := BankOp.retreat m loc first b.capacity
  have data : PushOp.Bank e.domain z loc lengths storage bank b next := editRetreat row inside
  let commit := fun a => PushOp.increment a loc bank.values.length
  have copy := ready.cells.copyBank handler apart code.storeCode caller found decl row data
    (fun j away => store_outside _ _ _ _ j away) region source call (by omega) commit
    (fun _ j _ outside => store_outside _ _ _ _ j (by unfold loc; omega))
  split
  · rename_i accept
    rw [if_pos accept] at copy
    obtain ⟨a,same,memory,through⟩ := copy
    have index : Deque.index next 0 b.capacity = next := by simp [Deque.index, inside]
    rw [index] at memory
    have count := same.count data
    have head : readLE (commit a) 4 (loc+8) = next :=
      (read_same _ _ (fun j lo hi => store_outside _ _ _ _ j (by omega))).trans (same.head data)
    have := row.row.small
    have size : readLE (commit a) 4 (loc+12) = (xs::bank.values).length :=
      read_store _ _ _ _ (by omega)
    have final := ready.bankEdit handler found decl row plan head size memory
    have kept : WalkSpills e.v (commit a) m := by
      intro j live
      have := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
      exact (store_outside _ _ _ _ j (by unfold loc poolBase; omega)).trans (same.caller j live)
    apply Link.ThroughMemory.map through
    intro back result
    exact final.bankSuccess handler (caller.keep kept)
      (code.finish.frontDone layout handler.move.image call descriptor result same.frame data.row separate count)
  rename_i bad
  rw [if_neg bad] at copy
  obtain ⟨a,same,touched,result⟩ := copy
  exact Link.ThroughMemory.done (same.reject handler ready caller found touched
    (code.finish.frontFailed layout handler.move.image call result same.frame))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
