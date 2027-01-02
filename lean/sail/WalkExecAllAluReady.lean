import WalkExecAllAluCall
import ExecPolicyPairMemory

/-! Shared policy return for a direct policy call and the ALU bridge.
  The latter has an extra 80-byte frame above the policy stack. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

structure PolicyResume (e : Main) (t : Registers) (ret : Nat) (b kind : UInt8) (m : RAM) : Prop where
  depth : t 2+96 ≤ e.v 2 ∧ e.v 2 ≤ t 2+176
  machine : t 10 = e.v 10
  kind : t 12 = kind.toNat
  dst : t 13 = b.toNat%16
  resume : ∀ {back z ok}, PolicyOp.Answer e.text e.domain back t ret z ok →
    WalkSpills e.v z m → (∀ i, t 2+40 ≤ i → i < e.v 2 → z i = m i) →
    AtStatus e.text e.domain back e.v e.caller e.pc z e.site e.owner (stepStatus ok.toNat)

def AluEntry (e : Main) (k : Scope) (pos : Nat) (b kind l r : UInt8) (rest : Bytes)
    (s : Cpu) (z : RAM) (work : Work) (calls : UInt32) (policy ret : Nat) :=
  ∃ t h, AluCall e s b kind l r policy ret t h ∧ ReadStep e.v h z ∧
    ExecutionState e.domain e.v h (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir (pos+3) rest) e.activation.stack

variable {e : Main} {k : Scope} {b kind l r : UInt8} {t w : Registers} {s : Cpu}
  {pos policy ret : Nat} {h m z : RAM} {work : Work} {calls : UInt32} {rest : Bytes}

theorem PolicyResume.packed
    (code : EffectCode e.text e.bytes e.addr e.start policy)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (call : PackedCall e.domain w t (e.site+216) (e.start+541) b kind h)
    (same : WalkSpills e.v m h) : PolicyResume e t (e.start+541) b kind m := by
  have := call.top.trans saved.args.sp
  exact ⟨by omega, call.machine.trans saved.call.machine, call.kind, call.dst,
    fun out spills _ => (saved.keep same).packedPolicyStatus code spills out⟩

theorem PolicyResume.keep (call : PolicyResume e t ret b kind h)
    (spills : WalkSpills e.v m h) (low : ∀ i, t 2+40 ≤ i → i < e.v 2 → m i = h i) :
    PolicyResume e t ret b kind m :=
  ⟨call.depth, call.machine, call.kind, call.dst, fun out same preserved =>
    call.resume out (fun i hi => (same i hi).trans (spills i hi))
      (fun i a z => (preserved i a z).trans (low i a z))⟩

theorem AluCall.prepare (call : AluCall e s b kind l r policy ret t h)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (budget : ExecBudget e.v h work calls) :
    PolicyOp.Stack e.domain t ret ∧ PolicyOp.VerifyMachine e.domain t h work ∧
    PolicyInputs e.domain t h (t 2+36) 2 e.bytes.length [l,r] := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  have := call.top
  have := call.reader
  have := call.machine
  have := space.room
  have := space.rom
  refine ⟨⟨call.fits, call.link, by omega, ?_⟩, ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩,
    ⟨?_, by omega, by omega, ?_, call.input, .inr (by omega), ?_⟩⟩
  · intro i lo hi
    unfold PolicyOp.base at lo hi
    exact entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.mapped i (by omega) (by omega)
  · rw [call.machine, budget.pool]
    unfold poolBase
    omega
  · rw [call.machine]; exact budget.spent
  · rw [call.machine]; exact budget.balance
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  · exact fun i lo hi => entry.stack i (by omega) (by omega)
  unfold PolicyOp.base
  omega

theorem AluCall.after (call : AluCall e s b kind l r policy ret t h)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (origin : e.addr = 0x1b658)
    (writes : ReadStep e.v h z)
    (state : ExecutionState e.domain e.v h (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack)
    (scratch : PolicyOp.Pair.Scratch t m h) :
    PolicyResume e t ret b kind m ∧ ReadStep e.v m z ∧
    ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length e.addr e.bytes
      work calls (k.reader e.activation e.dir pos rest) e.activation.stack := by
  have := call.top
  have := call.reader
  have := entry.top
  have := entry.high
  have := entry.machine
  have keep (i : Nat) (low : i < t 2-640 ∨ t 2+40 ≤ i) : m i = h i :=
    scratch i (by unfold PolicyOp.base; omega) (by omega)
  have saved : PolicyResume e t ret b kind h :=
    ⟨by omega, call.machine, call.kind, call.dst, call.resume⟩
  have changed : ReadStep e.v m h := fun i stack _ _ => keep i (by omega)
  refine ⟨saved.keep (fun i live => keep i (by omega)) (fun i lo _ => keep i (.inr lo)),
    changed.trans writes, ?_⟩
  apply readArgs (args := []) state entry origin space changed
  · exact state.budget.keep fun i lo _ => keep i (by omega)
  exact (read_same _ _ fun i lo _ => keep i (by omega)).trans state.driver.current.position

theorem aluOrdinal (writes : ReadStep e.v h z) (entry : DequeCaller e.domain e.v e.caller e.pc) :
    currentOrdinal e.v h = currentOrdinal e.v z := by
  have := entry.high
  have := entry.top
  have := entry.machine
  have keep (n : Nat) (h' : n = 64 ∨ n = 65) :
      readLE h 1 (e.v 10+n) = readLE z 1 (e.v 10+n) :=
    read_same _ _ (fun i lo hi => writes i (by omega) (by omega) (by omega))
  rw [currentOrdinal, keep 65 (.inr rfl), keep 64 (.inl rfl)]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
