import Lean.Util.CollectAxioms
import RegScript.CSource.Public.Pool

namespace RegScript.CSource.Public.Pool
open ReleasePool (Input)
open Workspace (Allocator Cleanup Store Result)
open DeclaredWorkspace (Workspace)

/-- A transaction can reach a bank request only after the authenticated
contributions reserve enough block units for the entire input list. -/
def failure (ctx : Context) (tx : Host.Tx) (inputs : List Input)
    (block : Nat) (w : Workspace) : Option (Nat × BatchCursor.Request) := do
  let charges ← ReleasePool.resolve ZstdTransport.decode tx inputs
  let (_,ticks) ← Admission.reserve block charges
  denied ctx tx 0 inputs ticks.toUInt32 w

noncomputable def settle (a : Allocator) (c : Cleanup) (ctx : Context)
    (decode : ZstdTransport.Decoder) (tx : Host.Tx) (inputs : List Input) (block : Nat)
    (w : Workspace) (bytes : Nat) (fields : Store) :
    Option (Result (Option ReleasePool.Result)) := do
  let some (left,ticks) := Reserve.admit decode tx inputs block | return ⟨none,fields,[]⟩
  let reply ← run a c ctx decode tx bytes 0 inputs ticks.toUInt32 w fields
  return ⟨reply.value.map (fun (rs,t) => ⟨left,t,rs⟩),reply.fields,reply.trace⟩

theorem settle_eq (a : Allocator) (c : Cleanup) (ctx : Context)
    (tx : Host.Tx) (inputs : List Input) (block : Nat) (w : Workspace) (bytes slots : Nat)
    (size : w.residentSlots = slots) :
    let failed := (failure ctx tx inputs block w).isSome
    settle a c ctx ZstdTransport.decode tx inputs block w bytes (Workspace.initialFields slots) =
      some ⟨if failed then none else Scheduled.transaction tx inputs block,
        Workspace.finalFields failed slots,[]⟩ := by
  dsimp only
  rw [settle,Reserve.admit_eq,failure,Scheduled.transaction,ReleasePool.verifyTransaction]
  cases ReleasePool.resolve ZstdTransport.decode tx inputs with
  | none => rfl
  | some charges =>
    simp only [bind,Option.bind_some]
    cases Admission.reserve block charges with
    | none => rfl
    | some pair =>
      obtain ⟨left,ticks⟩ := pair
      simp only [Option.bind_some,run_eq a c ctx tx bytes slots _ _ _ w size]
      cases denied ctx tx 0 inputs ticks.toUInt32 w with
      | some => rfl
      | none => cases ReleasePool.run Scheduled.verify tx 0 inputs ticks.toUInt32 <;> rfl

/-- One constructor, the imported reservation, all participating calls,
a single error query and destruction. Allocation failure is distinct
from ordinary transaction rejection even though both drop all receipts. -/
theorem transaction (a : Allocator) (fits : a.fits) (pre : UInt64) (s : Workspace.Storage)
    (c : Cleanup) (ctx : Context) (initial : FourHNative.Memory) (tx : Host.Tx)
    (inputs : List Input) (block : Nat) :
    let w := Workspace.backing s (15 + pre.toNat)
    let failed := (failure ctx tx inputs block w).isSome
    Workspace.withMemory a pre s c
        (settle a c ctx (ZstdTransport.native initial) tx inputs block) =
      some (Workspace.expected a pre.toNat
        (if failed then none else Scheduled.transaction tx inputs block) failed) := by
  rw [ZstdTransport.native_eq,← ZstdTransport.decode_eq]
  apply Workspace.withMemory_eq fits
  intro bytes _
  exact settle_eq _ _ _ _ _ _ _ _ _ rfl

theorem available {ctx : Context} {w : Workspace} (first : w.available)
    (tx : Host.Tx) (inputs : List Input) (block : Nat)
    (later : ∀ i < inputs.length, (Workspace.backing (ctx.after i) w.residentSlots).available) :
    failure ctx tx inputs block w = none := by
  cases failed : failure ctx tx inputs block w with
  | none => rfl
  | some pair =>
    obtain ⟨j,q⟩ := pair
    simp only [failure,bind,Option.bind_eq_some_iff] at failed
    obtain ⟨_,_,⟨_,ticks⟩,_,missing⟩ := failed
    obtain ⟨_,bound,pos,hi,origin⟩ := denied_bounds (ticks := ticks.toUInt32) missing
    rcases origin with null | ⟨k,_,lt,null⟩
    · obtain ⟨_,ok⟩ := first q.bytes hi pos
      rw [ok] at null
      contradiction
    · obtain ⟨_,ok⟩ := later k (by omega) q.bytes hi pos
      simp only [Workspace.backing,null] at ok
      contradiction

open Lean in
run_cmd do
  for name in [``transaction, ``available, ``denied_bounds, ``run_eq] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end RegScript.CSource.Public.Pool
