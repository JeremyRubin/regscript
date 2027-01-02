import WalkExecAllSpecial
import WalkExecAllFlags
import WalkExecPackedCall

/-! The scanned kind determines both the actual call target and the
  return address in the packed switch. The bank destination and long
  signature encoding must be valid before handler entry. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

variable {e : Main} {k : Scope} {pos cursor : Nat} {b kind : UInt8}
  {bs : Bytes} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {policy byte slice product bank route : Nat}

theorem bankRoute (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166) :
    PackedPolicy.target kind = 565 :=
  (show ∀ i : Fin 256, 64 ≤ i.val ∧ i.val ≤ 166 →
    PackedPolicy.target (UInt8.ofFin i) = 565 by decide +kernel) kind.toFin range

private theorem notMarker (live : PackedPolicy.target kind ≠ 154) :
    policyMarker kind.toNat = false :=
  (show ∀ i : Fin 256, PackedPolicy.target (UInt8.ofFin i) ≠ 154 →
    policyMarker i.val = false by decide +kernel) kind.toFin live

def PackedEntry (e : Main) (route pc : Nat) (k : Scope) (pos : Nat)
    (b kind : UInt8) (bs : Bytes) (s : Cpu) (w : Registers) (m : RAM)
    (work : Work) (calls : UInt32) :=
  let cur := k.reader e.activation e.dir (pos+2) bs
  PackedPolicy.target kind = route ∧ policyMarker kind.toNat = false ∧
  ∃ fuel t, WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner ∧
    PackedCall e.domain w t (e.site+216) (packedResume e.start route) b kind m ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur e.activation.stack ∧
    PolicyInputs e.domain t m (e.caller 11+cur.first) cur.len e.bytes.length bs ∧
    Link.AtPC e.text e.domain s fuel pc t m

theorem overlong_other (ne : kind ≠ 36) (bs : Bytes) : overlong kind bs = false := by
  unfold overlong
  split <;> simp [ne]

theorem overlong_route (target : PackedPolicy.target kind = route)
    (other : route ≠ 621) (bs : Bytes) : overlong kind bs = false := by
  apply overlong_other
  rintro rfl
  exact other (target.symm.trans (by decide +kernel))

theorem Paid.enterPacked
    (paid : Paid e inv k pos b (kind::bs) st s a z work calls cursor w)
    (address : e.addr = 0x1bca0)
    (code : PackedCode e.text e.start byte policy slice product bank)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (family : b.toNat / 16 = 11) (target : PackedPolicy.target kind = route)
    (live : route ≠ 154) (dst : route = 565 → b.toNat % 16 < 15)
    (canonical : overlong kind bs = false) :
    ∃ m, BeforeArgs e.v m a ∧
      PackedEntry e route (packedHandler policy slice product bank route) k pos b kind bs
        s w m (Batch.unitCost work) (calls+1) := by
  have normal := notMarker (kind := kind) (target ▸ live)
  have step := paid.op
  have head := Suspended.rest_after paid.before.head
  rw [address] at step
  obtain ⟨m, writes, result⟩ := step.packedCall code entry space head family (target ▸ live) canonical
  rw [target, if_neg (by omega)] at result
  obtain ⟨fuel, t, caller, args, state, inputs, hit⟩ := result
  rw [Scope.afterByte paid.before.head] at state head inputs
  rw [Scope.afterByte head, ← address] at state
  refine ⟨m, writes.before.trans paid.writes, target, normal,
    fuel, t, caller, args, state, ?_, hit⟩
  have len : pos+1+(kind::bs).length = pos+2+bs.length := by simp; omega
  simp only [Scope.reader, len] at inputs ⊢
  exact inputs

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
