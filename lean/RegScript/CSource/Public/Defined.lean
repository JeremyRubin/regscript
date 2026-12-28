import RegScript.CSource.Public.Resident
import RegScript.CSource.Physical.CheckedEngine

namespace RegScript.CSource.Public
open PooledEntry ReleasePublic
open Workspace (Allocator Cleanup Result Store)
open DeclaredWorkspace (Workspace)

/-! The wrapper interpreter uses backed witness spans and disjoint caller
objects. An absent balance or result models a null pointer. These statements
start with a resident workspace and allow its bank allocator to fail. -/

/-- A failed entry debit skips the body but still reaches the epilogue.
Only a denied read schedule may suppress a requested physical execution.
In every case the actual report or skip determines the finalizer input. -/
def StrictReply (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes : Nat) (fields : Store) (plan : Declared.Next) (reply : Result (Bool × Receipt)) : Prop :=
  match plan with
  | .returned ok frame =>
    reply = ⟨(ok,frame.output.getD {}),Workspace.enter fields frame.clearedError,[]⟩
  | .finish rest args frame call =>
    ∃ report, (match call with
      | none => report = PhysicalBody.Report.done none
      | some (e,r) => m.execute w e r = some report ∧
        if ExecutionReads.permitted m.host m.schedule e r then
          PhysicalBody.report Physical.checkedEngine m.order w m.scratch m.host e.decoded e.stream r =
            some report
        else report = .done none) ∧
      ∃ after final,
        (match report with
          | .done _ => some (Workspace.enter fields frame.clearedError)
          | .failed _ => Workspace.bankError a bytes (Workspace.enter fields frame.clearedError)) =
          some after ∧
        Workspace.finish a c bytes after = some final ∧
        Declared.complete rest args frame final.value.truth report.receipt = some reply.value ∧
        reply.fields = final.fields ∧ reply.trace = final.trace

theorem respond_report {a : Allocator} {c : Cleanup} {m : Machine} {w : Workspace}
    {bytes : Nat} {fields : Store} {plan : Declared.Next} {reply : Result (Bool × Receipt)}
    (answered : respond a c m w bytes fields plan = some reply) :
    StrictReply a c m w bytes fields plan reply := by
  cases plan with
  | returned ok frame =>
    rw [respond] at answered
    exact (Option.some.inj answered).symm
  | finish rest args frame call =>
    rcases call with _|⟨e,r⟩ <;>
      simp only [respond,bind,Option.bind_eq_some_iff] at answered <;>
      obtain ⟨report,ran,tail⟩ := answered <;>
      refine ⟨report,?_,?_⟩
    · exact (Option.some.inj ran).symm
    rotate_left
    · refine ⟨ran,?_⟩
      rw [Machine.execute] at ran
      cases permitted : ExecutionReads.permitted m.host m.schedule e r <;> rw [permitted] at ran
      · exact (Option.some.inj ran).symm
      · rw [Physical.checkedEngine_eq]
        exact ran
    all_goals cases report <;> simp only [Option.bind_eq_some_iff] at tail
    all_goals
      obtain ⟨after,store,finish,finalized,_,complete,done⟩ := tail
      cases done
      exact ⟨after,finish,store,finalized,complete,rfl,rfl⟩

/-- Either the wrapper returned directly, or the imported dispatch,
callee and continuation all returned. Both routes retain the workspace
state and the same observable result as the composed entry. -/
def StrictEntry (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes : Nat) (fields : Store) (auth : Auth) (items : List Bytes)
    (entry : Execution Exit) (result : Result Exit) : Prop :=
  verifyWithMemory a c m w bytes fields auth items entry = some result ∧
  match entry with
  | .stuck => False
  | .done exit => result = ⟨exit,Workspace.enter fields exit.clearedError,[]⟩
  | .call request next =>
    ∃ plan reply, dispatch inputCode.val auth items request = some plan ∧
      respond a c m w bytes fields plan = some reply ∧
      StrictReply a c m w bytes fields plan reply ∧
      next reply.value.1 reply.value.2 = .done result.value ∧
      result.fields = Workspace.enter reply.fields result.value.clearedError ∧
      result.trace = reply.trace

/-- The complete result is unique at fixed inputs, including the
workspace fields and trace on failed calls. -/
theorem StrictEntry.unique {a : Allocator} {c : Cleanup} {m : Machine} {w : Workspace}
    {bytes : Nat} {fields : Store} {auth : Auth} {items : List Bytes}
    {entry : Execution Exit} {x y : Result Exit}
    (left : StrictEntry a c m w bytes fields auth items entry x)
    (right : StrictEntry a c m w bytes fields auth items entry y) : x = y :=
  Option.some.inj (left.1.symm.trans right.1)

theorem verify_call {a : Allocator} {c : Cleanup} {m : Machine} {w : Workspace}
    {bytes : Nat} {fields : Store} {auth : Auth} {items : List Bytes}
    {entry : Execution Exit} {result : Result Exit}
    (returned : verifyWithMemory a c m w bytes fields auth items entry = some result) :
    StrictEntry a c m w bytes fields auth items entry result := by
  refine ⟨returned,?_⟩
  cases entry with
  | stuck => cases returned
  | done exit => exact (Option.some.inj returned).symm
  | call request next =>
    simp only [verifyWithMemory,resume,bind,Option.bind_eq_some_iff] at returned
    obtain ⟨reply,⟨plan,called,answered⟩,finished⟩ := returned
    refine ⟨plan,reply,called,answered,respond_report answered,?_⟩
    split at finished <;> cases finished
    exact ⟨by assumption,rfl,rfl⟩

/-- The pooled entry returns for every witness, including a missing
balance. It clears all supplied outputs on rejection. -/
theorem pooled_defined (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes : Nat) (prior : Bool) (auth : Auth) (items : List Bytes) (physical : Nat)
    (ticks : Option UInt32) (out : Option Receipt) :
    ∃ result, StrictEntry a c m w bytes (Workspace.finalFields prior w.residentSlots)
        auth items (run .pooled pooledCode.val ⟨items.length,physical⟩ ticks out) result ∧
      result.value.balance.isSome = ticks.isSome ∧ result.value.output.isSome = out.isSome ∧
      (ticks = none → result.value.ok = false) ∧
      (result.value.ok = false → result.value.balance = ticks.map (fun _ => 0) ∧
        result.value.output = written out {}) := by
  rw [pooled_code]
  refine ⟨_,verify_call (execute_pooled a c m w bytes _ prior auth items physical ticks out),?_⟩
  cases ticks with
  | none =>
    simp only [pooledFailure,Option.bind_none,ReleasePublic.pooled,zero,written]
    simp
  | some n =>
    split
    · simp [written]
    simp only [ReleasePublic.pooled]
    split
    · simp only [Option.map_some,Option.isSome_some,reduceCtorEq,false_implies,true_and,
        written,Option.isSome_map]
      intro rejected
      obtain ⟨balance,receipt⟩ := failure_zero rejected
      simp only [balance,receipt,and_self]
    · simp [zero,written]

/-- Standalone calls reserve their own budget and have no execution
schedule. Failure clears a supplied receipt and leaves a null result absent. -/
theorem standalone_defined (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes : Nat) (prior : Bool) (auth : Auth) (items : List Bytes) (out : Option Receipt)
    (plain : m.schedule = none) :
    ∃ result, StrictEntry a c m w bytes (Workspace.finalFields prior w.residentSlots)
        auth items (run .standalone standaloneCode.val ⟨items.length,0⟩ none out) result ∧
      result.value.balance = none ∧ result.value.output.isSome = out.isSome ∧
      (result.value.ok = false → result.value.output = written out {}) := by
  rw [standalone_code]
  refine ⟨_,verify_call (execute_standalone a c m w bytes _ prior auth items out plain),?_⟩
  split
  · simp [written]
  simp only [standalone]
  split
  · simp [written]
  split
  · split
    · simp [written]
    simp only [true_and,written,Option.isSome_map]
    intro rejected
    rw [(failure_zero rejected).2]
  · simp [written]

end RegScript.CSource.Public
