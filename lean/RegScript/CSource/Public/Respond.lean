import RegScript.ExecutionVerifier
import RegScript.CSource.Physical.Demand
import RegScript.CSource.Public.Input
import RegScript.CSource.Workspace.Lifetime

namespace RegScript.CSource.Public
open PooledEntry ReleasePublic
open Workspace (Allocator Cleanup Store Result)
open BatchCursor (Request)
open DeclaredWorkspace (Workspace)

structure Machine where
  order : BatchCursor.Order
  scratch : Driver.Scratch
  layoutScratch : Driver.Scratch
  host : ReleaseMachine.Host
  schedule : Option ByteArray

noncomputable def Machine.execute (m : Machine) (w : Workspace)
    (e : Input) (r : Receipt) : Option PhysicalBody.Report :=
  bif ExecutionReads.permitted m.host m.schedule e r then
    PhysicalBody.report (PhysicalSite.engine m.layoutScratch) m.order w m.scratch
      m.host e.decoded e.stream r
  else some (.done none)

def Machine.receipts (m : Machine) : ReceiptBody := fun e r =>
  (ExecutionReads.run m.schedule m.host e.decoded e.stream r.remaining.toNat).map
    (ReleaseInterpreter.bodyReceipt r)

def Machine.denied (m : Machine) (w : Workspace) (e : Input) (r : Receipt) : Option Request :=
  bif ExecutionReads.permitted m.host m.schedule e r then
    PhysicalBody.denied w e.decoded r.remaining.toNat
  else none

theorem executes (m : Machine) (w : Workspace) (e : Input) (r : Receipt) (size : sizeOK e) :
    m.execute w e r =
      some (match m.denied w e r with
      | some request => .failed request
      | none => .done (m.receipts e r)) := by
  rw [Machine.execute,Machine.denied,Machine.receipts,
    ← ExecutionReads.permitted_eq m.host m.schedule e r]
  cases ExecutionReads.permitted m.host m.schedule e r with
  | false => rfl
  | true =>
    exact PhysicalBody.report_eq _ (PhysicalSite.main_agrees m.layoutScratch)
      (fun _ _ _ => Physical.cell_services _) m.order w m.scratch m.host e.decoded e.stream r size.2

/-- A direct return skips finalization. Otherwise the epilogue sees
the result of finishing the workspace left by the physical call. -/
noncomputable def respond (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes : Nat) (fields : Store) : Declared.Next → Option (Result (Bool × Receipt))
  | .returned ok frame => some ⟨(ok,frame.output.getD {}),Workspace.enter fields frame.clearedError,[]⟩
  | .finish rest args frame call => do
    let fields := Workspace.enter fields frame.clearedError
    let report ← match call with
      | none => some (PhysicalBody.Report.done none)
      | some (e,r) => m.execute w e r
    let after ← match report with
      | .done _ => some fields
      | .failed _ => Workspace.bankError a bytes fields
    let reply ← Workspace.finish a c bytes after
    let result ← Declared.complete rest args frame reply.value.truth report.receipt
    return ⟨result,reply.fields,reply.trace⟩

def observed (slots : Nat) (failure : Option Request)
    (answer : Option (Bool × Receipt)) : Option (Result (Bool × Receipt)) :=
  match failure with
  | some _ => some ⟨(false,{}),Workspace.finalFields true slots,[]⟩
  | none => answer.map fun v => ⟨v,Workspace.finalFields false slots,[]⟩

def fundedRequest (m : Machine) (w : Workspace) (e : Input) (balance : Option UInt32) : Option Request := do
  let ticks ← balance.elim (rawBudget e) some
  let r ← atEntry e.decoded.length ticks
  m.denied w e r

theorem respond_funded (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes slots : Nat) (prior : Bool) (e : Input) (wire : Nat) (ticks : Option UInt32) (out : Option Receipt)
    (size : sizeOK e) :
    let next := Declared.funded e wire (Witness.cleared ticks out)
    respond a c m w bytes (Workspace.finalFields prior slots) next =
      observed slots (fundedRequest m w e ticks) (next.answer m.receipts true) := by
  have reset : Workspace.enter (Workspace.finalFields prior slots) (Witness.cleared ticks out).clearedError =
      Workspace.initialFields slots := Workspace.enter_eq prior slots
  have balance : (Witness.cleared ticks out).balance = ticks := rfl
  simp only [Declared.funded,balance,fundedRequest,bind]
  cases ticks.elim (rawBudget e) some with
  | none => cases prior <;> rfl
  | some n =>
    simp only [Option.bind_some]
    cases atEntry e.decoded.length n with
    | none =>
      simp only [Option.map_none,respond,reset,Declared.Next.answer,Workspace.resident_finish,
        bind,Option.bind_some,Declared.complete_eq]
      rfl
    | some r =>
      simp only [Option.map_some,Option.bind_some,respond,reset,executes m w e r size,
        Declared.Next.answer,Declared.complete_eq]
      cases m.denied w e r with
      | none =>
        simp only [bind,Option.bind_some,Workspace.resident_finish]
        rfl
      | some request =>
        simp only [bind,Workspace.bankError_eq,Option.bind_some,Workspace.bankError_finish]
        cases out <;> rfl

end RegScript.CSource.Public
