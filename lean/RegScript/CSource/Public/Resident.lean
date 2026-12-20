import RegScript.CSource.Public.Failure
import RegScript.CSource.Public.Model

namespace RegScript.CSource.Public
open PooledEntry ReleasePublic RestrictedC.Verifier.Walk
open Workspace (Allocator Cleanup Result)
open DeclaredWorkspace (Workspace)

def pooledFailure (m : Machine) (w : Workspace) (auth : Auth) (items : List Bytes)
    (physical : Nat) (ticks : Option UInt32) : Option BatchCursor.Request :=
  ticks.bind fun n => failedRequest m w auth items physical (some n)

/-- Both wrappers resume exactly once. On allocation failure the
callee returns false and a zero receipt to that same continuation. -/
private theorem resume_call (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes slots : Nat) (prior : Bool) (auth : Auth) (items : List Bytes) (request : Call)
    (out : Option Receipt) (k : Bool → Receipt → Exit) (normal : Exit)
    (target : dispatch Witness.source auth items request =
      prepare Witness.source auth items request.physical request.balance out)
    (standalone : request.balance = none → request.physical = 0)
    (scope : request.balance = none → standaloneScope items)
    (uncleared : ∀ b r, (k b r).clearedError = false)
    (ok : (Execution.call request (fun b r => .done (k b r))).answer
      (verifyInput Witness.source m.receipts auth true items) = some normal) :
    let failure := failedRequest m w auth items request.physical request.balance
    verifyWithMemory a c m w bytes (Workspace.finalFields prior slots) auth items
        (.call request (fun b r => .done (k b r))) =
      some ⟨if failure.isSome then k false {} else normal,Workspace.finalFields failure.isSome slots,[]⟩ := by
  intro failure
  rw [verifyWithMemory,resume,input_code,target,prepare_respond a c m w bytes slots prior auth items
    request.physical request.balance out standalone scope]
  rw [Execution.answer,verifyInput,target] at ok
  cases h : (prepare Witness.source auth items request.physical request.balance out).bind
      (Declared.Next.answer m.receipts true) with
  | none => rw [h] at ok; cases ok
  | some reply =>
    obtain ⟨b,r⟩ := reply
    rw [h] at ok
    change some (k b r) = some normal at ok
    cases ok
    unfold failure
    cases failedRequest m w auth items request.physical request.balance <;>
      simp only [uncleared,Workspace.enter] <;> rfl

private theorem pooled_model (m : Machine) (auth : Auth) (items : List Bytes)
    (physical : Nat) (ticks : Option UInt32) :
    pooledEntry m.receipts auth true items physical ticks =
      ReleasePublic.pooled (ExecutionReads.run m.schedule) m.host auth true items physical ticks := by
  cases ticks <;> cases h : unpack items (some physical) <;>
    simp only [pooledEntry,ReleasePublic.pooled,h] <;> rfl

theorem execute_pooled (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes slots : Nat) (prior : Bool) (auth : Auth) (items : List Bytes) (physical : Nat)
    (ticks : Option UInt32) (out : Option Receipt) :
    let result := ReleasePublic.pooled (ExecutionReads.run m.schedule) m.host auth true items physical ticks
    let failure := pooledFailure m w auth items physical ticks
    let normal : Exit :=
      ⟨result.ok,ticks.map (fun _ => result.balance),written out result.result,ticks.isNone⟩
    let failed : Exit := ⟨false,some 0,written out {},false⟩
    verifyWithMemory a c m w bytes (Workspace.finalFields prior slots) auth items
        (run .pooled importedPooled ⟨items.length,physical⟩ ticks out) =
      some ⟨if failure.isSome then failed else normal,Workspace.finalFields failure.isSome slots,[]⟩ := by
  cases ticks with
  | none => rw [missing_source]; cases prior <;> rfl
  | some n =>
    have ok := pooled_entry m.receipts auth true items physical (some n) out
    rw [pooled_source,pooled_model] at ok
    rw [pooled_source]
    exact resume_call a c m w bytes slots prior auth items _ (some {}) _ _
      (by simp [dispatch]) (by simp) (by simp) (by intros; rfl) ok

theorem execute_standalone (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace)
    (bytes slots : Nat) (prior : Bool) (auth : Auth) (items : List Bytes) (out : Option Receipt)
    (scope : standaloneScope items) (plain : m.schedule = none) :
    let result := standalone budget ReleaseInterpreter.run m.host auth true items
    let failure := failedRequest m w auth items 0 none
    let normal : Exit := ⟨result.2,none,written out result.1,false⟩
    let failed : Exit := ⟨false,none,written out {},false⟩
    verifyWithMemory a c m w bytes (Workspace.finalFields prior slots) auth items
        (run .standalone importedVerify ⟨items.length,0⟩ none out) =
      some ⟨if failure.isSome then failed else normal,Workspace.finalFields failure.isSome slots,[]⟩ := by
  have ok := standalone_entry m.receipts auth true items out scope
  have agrees : BodyAgrees m.receipts m.host := by
    intro e r _
    rw [Machine.receipts,plain]
    rfl
  rw [standalone_source,standaloneEntry_eq agrees] at ok
  rw [standalone_source]
  exact resume_call a c m w bytes slots prior auth items _ out _ _
    (by cases out <;> simp [dispatch]) (fun _ => rfl) (fun _ => scope) (by intros; rfl) ok

/-- A failed owned reservation zeros the balance and receipt. The host
can distinguish that case from ordinary rejection via the error query. -/
theorem resident_pooled (a : Allocator) (fits : a.fits) (pre : UInt64)
    (s : Workspace.Storage) (c : Cleanup) (order : BatchCursor.Order)
    (scratch layoutScratch : Driver.Scratch) (host : ReleaseMachine.Host) (auth : Auth)
    (items : List Bytes) (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    let m : Machine := ⟨order,scratch,layoutScratch,host,none⟩
    let w := Workspace.backing s (15 + pre.toNat)
    let failure := pooledFailure m w auth items physical ticks
    let result := ReleasePublic.pooled ReleaseInterpreter.run m.host auth true items physical ticks
    let normal : Exit :=
      ⟨result.ok,ticks.map (fun _ => result.balance),written out result.result,ticks.isNone⟩
    let failed : Exit := ⟨false,some 0,written out {},false⟩
    Workspace.withMemory a pre s c (fun mem bytes fields =>
      verifyWithMemory a c m mem bytes fields auth items
        (run .pooled pooledCode.val ⟨items.length,physical⟩ ticks out)) =
      some (Workspace.expected a pre.toNat (if failure.isSome then failed else normal) failure.isSome) := by
  intro m
  apply Workspace.withMemory_eq fits
  intro bytes _
  rw [pooled_code]
  exact execute_pooled a c m _ bytes _ false auth items physical ticks out

theorem resident_standalone (a : Allocator) (fits : a.fits) (pre : UInt64)
    (s : Workspace.Storage) (c : Cleanup) (order : BatchCursor.Order)
    (scratch layoutScratch : Driver.Scratch) (host : ReleaseMachine.Host) (auth : Auth)
    (items : List Bytes) (out : Option Receipt) (scope : standaloneScope items) :
    let m : Machine := ⟨order,scratch,layoutScratch,host,none⟩
    let w := Workspace.backing s (15 + pre.toNat)
    let failure := failedRequest m w auth items 0 none
    let result := standalone budget ReleaseInterpreter.run m.host auth true items
    let normal : Exit := ⟨result.2,none,written out result.1,false⟩
    let failed : Exit := ⟨false,none,written out {},false⟩
    Workspace.withMemory a pre s c (fun mem bytes fields =>
      verifyWithMemory a c m mem bytes fields auth items
        (run .standalone standaloneCode.val ⟨items.length,0⟩ none out)) =
      some (Workspace.expected a pre.toNat (if failure.isSome then failed else normal) failure.isSome) := by
  intro m
  apply Workspace.withMemory_eq fits
  intro bytes _
  rw [standalone_code]
  exact execute_standalone a c m _ bytes _ false auth items out scope rfl

end RegScript.CSource.Public
