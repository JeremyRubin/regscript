import WalkExecAllSpecial
import WalkExecAllFlags
import WalkExecPackedCall

/-! After a scanned bank frame, dispatch cannot hit the reserved
  ranges or reject the destination. The bank handler sees the bytes
  immediately after the kind and the original register selectors. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {k : Scope} {pos cursor fee : Nat} {b id arity kind : UInt8}
  {bs next rest : Bytes} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : Site} {policy take reader byte slice product bank : Nat} {atom : ReleaseControl.Atom}
  {args : List Arg}

private theorem bankRoute (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166) :
    policyMarker kind.toNat = false ∧ PackedPolicy.target kind = 528 :=
  (show ∀ i : Fin 256, 64 ≤ i.val ∧ i.val ≤ 166 →
    policyMarker i.val = false ∧ PackedPolicy.target (UInt8.ofFin i) = 528 by
      decide +kernel) kind.toFin range

def BankEntry (e : Main) (bank : Nat) (k : Scope) (pos : Nat)
    (b kind : UInt8) (bs : Bytes) (s : Cpu) (w : Registers) (m : RAM)
    (work : Work) (calls : UInt32) :=
  let cur := k.reader e.dir (pos+2) bs
  ∃ fuel t, WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
    PackedCall e.domain w t (e.site+214) (packedResume e.start 528) b kind m ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur [] ∧
    PolicyInputs e.domain t m (e.caller 11+cur.first) cur.len e.bytes.length bs ∧
    Link.AtPC e.text e.domain s fuel bank t m

theorem Paid.enterBank
    (paid : Paid e inv k pos b (kind::bs) st s a z work calls cursor w)
    (address : e.addr = 0x1b078)
    (code : PackedCode e.text e.start byte policy slice product bank)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (family : b.toNat / 16 = 11) (dst : b.toNat % 16 < 15)
    (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166) :
    ∃ m, BeforeArgs e.v m a ∧
      BankEntry e bank k pos b kind bs s w m (Batch.unitCost work) (calls+1) := by
  obtain ⟨normal, target⟩ := bankRoute range
  have step := paid.op
  have head := Suspended.rest_after paid.before.head
  rw [address] at step
  obtain ⟨m, writes, result⟩ := step.packedCall code entry space head family normal
  rw [target, if_neg (by omega)] at result
  obtain ⟨fuel, t, caller, args, state, inputs, hit⟩ := result
  rw [Scope.afterByte paid.before.head] at state head inputs
  rw [Scope.afterByte head, ← address] at state
  refine ⟨m, writes.before.trans paid.writes, fuel, t, caller, args, state, ?_, hit⟩
  have len : pos+1+(kind::bs).length = pos+2+bs.length := by simp; omega
  simp only [Scope.reader, len] at inputs ⊢
  exact inputs

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
