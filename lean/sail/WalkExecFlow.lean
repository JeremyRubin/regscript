import WalkExecCopyReplay
import WalkExecSourceRange

/-! A successful range supplies the registers seen by its continuation.
  In a loop, files i is the file at entry to visit i. Rejection ends
  the path even when the budget would run out at an earlier debit. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

structure FlowResult where
  file : Register → Bytes
  cost : Nat
  ticks : Nat

def flowCharge (cost ticks : Nat) (out : Option FlowResult) :=
  out.map fun r => { r with cost := cost+r.cost, ticks := ticks+r.ticks }

theorem flowCharge.add (cost ticks fee count : Nat) (out : Option FlowResult) :
    flowCharge cost ticks (flowCharge fee count out) =
      flowCharge (cost+fee) (ticks+count) out := by
  cases out <;> simp [flowCharge, Nat.add_assoc]

inductive Flow (width : Nat) (banks : List ReleaseMachine.Bank) :
    List Nat → Nat → (Register → Bytes) → Bytes → Option FlowResult → Prop where
  | metered {ids depth file bs cost ticks} :
      MeteredRange (Tests.sources file banks) ids depth bs cost ticks →
      Flow width banks ids depth file bs (some ⟨file, cost, ticks⟩)
  | rejected {ids depth file bs} :
      RejectedRange (Tests.sources file banks) ids depth bs →
      Flow width banks ids depth file bs none
  | pair {ids depth file op arg bs out} :
      IsReserved op → Flow width banks ids depth file bs out →
      Flow width banks ids depth file (op::arg::bs) (flowCharge 1 1 out)
  | verify {ids : List Nat} {depth file sel bs fee out} :
      (Tests.sources file banks).verify sel ids.head? = some fee →
      Flow width banks ids depth file bs out →
      Flow width banks ids depth file (0x52::sel::bs) (flowCharge (1+fee) 1 out)
  | copy {ids : List Nat} {depth file} {b sel : UInt8} {xs bs out} :
      b.toNat / 16 = 11 → b.toNat % 16 < 15 → AssignValue width file ids.head? sel xs →
      Flow width banks ids depth (copyFile file b xs) bs out →
      Flow width banks ids depth file (b::0x15::sel::bs) (flowCharge (1+VM.units xs.length) 1 out)
  | missing {ids : List Nat} {depth file} {b sel : UInt8} {bs} :
      b.toNat / 16 = 11 → b.toNat % 16 < 15 →
      SourceOp.value file banks ids.head? sel = none →
      Flow width banks ids depth file (b::0x15::sel::bs) none
  | branch {ids : List Nat} {depth : Nat} {file sel bs} {x : BranchPrefix}
      {yes next cost ticks out} :
      depth < 32 → x.Read bs → (Tests.sources file banks).branch sel ids.head? = some yes →
      Flow width banks ids (depth+1) file (x.arm yes) (some ⟨next, cost, ticks⟩) →
      Flow width banks ids depth next x.tail out →
      Flow width banks ids depth file (0x53::sel::bs) (flowCharge (1+cost) (1+ticks) out)
  | branchStopped {ids : List Nat} {depth : Nat} {file sel bs} {x : BranchPrefix} {yes} :
      depth < 32 → x.Read bs → (Tests.sources file banks).branch sel ids.head? = some yes →
      Flow width banks ids (depth+1) file (x.arm yes) none →
      Flow width banks ids depth file (0x53::sel::bs) none
  | loop {ids : List Nat} {depth bs} {x : Prefix} {files : Nat → Register → Bytes}
      {fees dispatches : Nat → Nat} {out} :
      ids.length < 4 → readLoop bs = some x → x.width.toNat ≠ 0 →
      (∀ i, i ≤ x.last.toNat →
        Flow width banks (i::ids) depth (files i) (x.rest.take x.width.toNat)
          (some ⟨files (i+1), fees i, dispatches i⟩)) →
      Flow width banks ids depth (files (x.last.toNat+1)) (x.rest.drop x.width.toNat) out →
      Flow width banks ids depth (files 0) (0x50::bs)
        (flowCharge (VM.units x.width.toNat+1+visitTotal fees 0 (x.last.toNat+1))
          (1+visitTotal dispatches 0 (x.last.toNat+1)) out)
  | loopStopped {ids : List Nat} {depth bs} {x : Prefix} {bad : Nat}
      {files : Nat → Register → Bytes} {fees dispatches : Nat → Nat} :
      ids.length < 4 → readLoop bs = some x → x.width.toNat ≠ 0 → bad ≤ x.last.toNat →
      (∀ i, i < bad →
        Flow width banks (i::ids) depth (files i) (x.rest.take x.width.toNat)
          (some ⟨files (i+1), fees i, dispatches i⟩)) →
      Flow width banks (bad::ids) depth (files bad) (x.rest.take x.width.toNat) none →
      Flow width banks ids depth (files 0) (0x50::bs) none

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
