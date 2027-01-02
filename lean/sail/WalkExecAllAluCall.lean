import WalkExecAllLiteralMemory
import WalkExecAllMoveStep
import WalkExecMoveEntry
import WalkExecVerifyRun

/-! The ALU bridge advances the real reader over both packed bytes,
  then calls the policy operation with a two-byte reader on the stack.
  Its return restores the bridge frame before the walker resumes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

structure AluCall (e : Main) (s : Cpu) (b kind l r : UInt8) (policy ret : Nat)
    (t : Registers) (m : RAM) : Prop where
  top : t 2 + 176 = e.v 2
  fits : ∀ i, t i < 2^64
  link : t 1 = address ret
  machine : t 10 = e.v 10
  reader : t 11 = t 2+8
  kind : t 12 = kind.toNat
  dst : t 13 = b.toNat%16
  input : OperandReader (t 11) (t 2+36) 2 m [l,r]
  hit : ∃ fuel, Link.AtPC e.text e.domain s fuel policy t m
  resume : ∀ {back z ok}, PolicyOp.Answer e.text e.domain back t ret z ok →
    WalkSpills e.v z m → (∀ i, t 2+40 ≤ i → i < e.v 2 → z i = m i) →
    AtStatus e.text e.domain back e.v e.caller e.pc z e.site e.owner (stepStatus ok.toNat)

def AluRead (e : Main) (k : Scope) (pos : Nat) (b x y : UInt8) (rest : Bytes)
    (s : Cpu) (z : RAM) (work : Work) (calls : UInt32) (policy ret : Nat) :=
  match Extensions.Alu.decode x y with
  | none => FailedRange e.text e.domain s e.v e.caller e.pc z e.site e.owner
  | some [kind,l,r] => ∃ t m, AluCall e s b kind l r policy ret t m ∧ ReadStep e.v m z ∧
      ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
        work calls (k.reader e.activation e.dir (pos+3) rest) e.activation.stack
  | _ => False

def AluReader (e : Main) (lengths storage policy ret : Nat) :=
  ∀ {k pos b x y rest st s a z work calls cursor w},
    Paid e (invariant e (Cells e lengths storage)) k pos b (x::y::rest)
      st s a z work calls cursor w →
    b.toNat/16 = 8 → Extensions.Alu.slot x y < 996 →
    AluRead e k pos b x y rest s z (Batch.unitCost work) (calls+1) policy ret

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
