import WalkExecAllBankFields
import WalkExecAllSliceEntry
import WalkExecAllWriteState
import ExecBankDispatch

/-! The six non-indexed families have no further operands. READ and
  BWRITE both enter at +26 with the validated age encoding still unread. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

def BankPlain (e : Main) (lengths storage start op : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) :=
  ∀ {k pos rest st m work calls cursor b v pc id bank u s fuel},
    WriteState e lengths storage k pos rest st m work calls cursor →
    SliceCaller e v pc b m → ∀ dst : b.toNat%16 < 15,
    st.banks[id]? = some bank →
    BankOp.Active e.domain v u pc m id op (poolBase e.v) →
    Link.AtPC e.text e.domain s fuel (start+BankOp.arm op) u m →
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (body k.ids.head? b op id none st dst bank)
      (e.live (invariant e (Cells e lengths storage)) k pos rest)

def BankIndexed (e : Main) (lengths storage start op : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) :=
  ∀ {k pos tail rest st m work calls cursor b v pc id bank u s fuel kind age},
    WriteState e lengths storage k pos tail st m work calls cursor →
    SliceCaller e v pc b m → ∀ dst : b.toNat%16 < 15,
    st.banks[id]? = some bank →
    BankOp.Active e.domain v u pc m id op (poolBase e.v) →
    Link.AtPC e.text e.domain s fuel (start+26) u m →
    (kind = 166 ∨ kind = 160 ∨ 64 ≤ kind ∧ kind < 80) →
    bankBody e.dir.cursorBanks (b.toNat%16) kind id tail ReleaseBatch.u32 =
      some (.special (.bank (b.toNat%16) kind id age) rest) →
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (body k.ids.head? b op id age st dst bank)
      (e.live (invariant e (Cells e lengths storage)) k (pos+tail.length-rest.length) rest)

structure BankBranches (e : Main) (lengths storage start : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) : Prop where
  read : BankIndexed e lengths storage start 0 effects defs
  write : BankPlain e lengths storage start 1 effects defs
  push : BankPlain e lengths storage start 2 effects defs
  pop : BankPlain e lengths storage start 3 effects defs
  popFront : BankPlain e lengths storage start 4 effects defs
  count : BankPlain e lengths storage start 5 effects defs
  replace : BankIndexed e lengths storage start 6 effects defs
  pushFront : BankPlain e lengths storage start 7 effects defs

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v u : Registers}
  {m : RAM} {lengths storage pos cursor pc start id op fuel : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {tail rest : Bytes}
  {age : Option BankAge} {bank : ReleaseMachine.Bank}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BankBranches.run
    (branches : BankBranches e lengths storage start effects defs)
    (ready : WriteState e lengths storage k pos tail st m work calls cursor)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15)
    (range : 64 ≤ kind.toNat ∧ kind.toNat ≤ 166)
    (read : bankBody e.dir.cursorBanks (b.toNat%16) kind.toNat id tail ReleaseBatch.u32 =
      some (.special (.bank (b.toNat%16) kind.toNat id age) rest))
    (mode : opcode kind.toNat id = op)
    (found : st.banks[bankId kind.toNat id]? = some bank)
    (live : BankOp.Active e.domain v u pc m (bankId kind.toNat id) op (poolBase e.v))
    (hit : Link.AtPC e.text e.domain s fuel (start+BankOp.arm op) u m) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (body k.ids.head? b op (bankId kind.toNat id) age st dst bank)
      (e.live (invariant e (Cells e lengths storage)) k (pos+tail.length-rest.length) rest) := by
  by_cases indexed : op = 0 ∨ op = 6
  · have arg : kind.toNat = 166 ∨ kind.toNat = 160 ∨ 64 ≤ kind.toNat ∧ kind.toNat < 80 := by
      unfold opcode at mode
      split at mode
      · omega
      split at mode <;> omega
    have eq : bankId kind.toNat id = id := by
      simp [bankId, front, show kind.toNat ≠ 162 by omega]
    rw [eq] at found live ⊢
    rcases indexed with rfl | rfl
    · exact branches.read ready caller dst found live hit arg read
    exact branches.replace ready caller dst found live hit arg read
  obtain ⟨rfl,rfl⟩ := plain range read (by omega)
  rw [Nat.add_sub_cancel]
  have small : op < 8 := mode ▸ valid range
  have which : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 7 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branches.write ready caller dst found live hit
  · exact branches.push ready caller dst found live hit
  · exact branches.pop ready caller dst found live hit
  · exact branches.popFront ready caller dst found live hit
  · exact branches.count ready caller dst found live hit
  exact branches.pushFront ready caller dst found live hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
