import WalkScan
import WalkBankScan

/-! A direct call or batch produces an invalid result, a marker or a
  special frame with a known suffix. Those are exactly the cases
  needed to reuse the operand preflight transition. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {pc p len pos start d addr table origin : Nat}
  {s : Cpu} {m a : RAM} {wire bs : List UInt8} {fs : List Native.Scan.Saved}
  {dir : ReleaseControl.Directory} {current : Option Nat} {b : UInt8}
  {text bytes : List Nat} {l : Site}

def isCall (b : UInt8) := b = 0x5c ∨ b = 0x5d ∨ b = 0x5e

private def callForm : Option ReleaseControl.Frame → Prop
  | none | some (.ordinary .success) | some (.special ..) => True
  | _ => False

open ReleaseControl in
private theorem direct_form (restore : Bool) :
    callForm (directFrame dir current restore bs) := by
  by_cases allowed : (!restore || current.isNone) = true
  · unfold directFrame
    cases read : ReleaseBatch.record (arities dir) dir.cursorBanks.length bs with
    | none => simp [guard, allowed, callForm]
    | some x =>
      obtain ⟨call, rest⟩ := x
      by_cases valid : call.id < dir.routines.length
      · cases tag : callMarker dir current call.id <;> cases mask : dir.returns[call.id]? <;>
          simp [guard, allowed, valid, tag, mask, callForm]
      simp [guard, allowed, valid, callForm]
      trivial
  simp [directFrame, guard, allowed, callForm]
  trivial

open ReleaseControl in
private theorem call_form {depth : Nat} (kind : isCall b) :
    callForm (ReleaseControl.frame dir current depth b bs) := by
  rcases kind with rfl | rfl | rfl
  · exact direct_form false
  · change callForm (batchFrame dir current bs)
    unfold batchFrame
    cases ReleaseBatch.read (arities dir) dir.cursorBanks (callMarker dir current) bs with
    | none => trivial
    | some result => cases result <;> trivial
  exact direct_form true

theorem Returned.operand {depth : Nat} (kind : isCall b)
    (returned : Returned text domain s v pc p len (ReleaseControl.frame dir current depth b bs) m) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  have shape := call_form (dir := dir) (current := current) (depth := depth) (bs := bs) kind
  have ordinary : Extensions.reader dir current depth b bs = ReleaseControl.frame dir current depth b bs := by
    rcases kind with rfl | rfl | rfl <;> rfl
  rw [ReleaseRange.physical, ordinary]
  obtain ⟨cost, t, a, abi, status, hit, same, data⟩ := returned
  refine ⟨a, same, ?_⟩
  cases eq : ReleaseControl.frame dir current depth b bs with
  | none =>
    rw [eq] at status
    exact ⟨cost,t,abi,status,hit⟩
  | some result =>
    rw [eq] at shape status data
    cases result with
    | ordinary fr =>
      cases fr <;> first | contradiction | exact ⟨cost,t,abi,status,hit⟩
    | special op rest => exact ⟨⟨cost,t,abi,status,hit⟩,data rest rfl⟩

theorem Bank.Cell.field {n ptr value : Nat} (h : Bank.Cell domain v m n ptr value)
    (sp : w 2 = base v) (rd : w 11 = v 12) : Batch.Field domain w n ptr := by
  have bottom : Batch.base w = v 2-288 :=
    (congrArg (fun x => x-176) sp).trans (Nat.sub_sub (v 2) 112 176)
  refine ⟨h.fits, h.mapped, ?_, by rw [rd]; exact h.reader⟩
  rw [bottom, sp]
  have := h.stack
  unfold base
  omega

theorem Bank.Bindings.forCall {banks : List UInt8} (fields : Bank.Bindings domain v m d banks)
    (h : Caller domain v pc p len) :
    Batch.Bindings domain (nested start v p len b bs) d banks.length (consumed v len b bs m) := by
  have args := h.args (start := start) (b := b) (bs := bs)
  refine ⟨?_, ?_, fields.size.field nested_sp args.2,
    fields.size.read h.consumedOutside, fields.small, ?_⟩
  · rw [args.1]
    exact fields.pool.field nested_sp args.2
  · rw [args.1]
    exact fields.pool.read h.consumedOutside
  intro i valid
  exact (fields.slot i valid).field nested_sp args.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
