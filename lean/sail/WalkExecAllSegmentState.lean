import WalkExecAllSegmentInput
import ExecSegmentDescriptors
import ExecSegmentCharge
import ExecSegmentSingle
import ExecSegmentPlural

/-! The selector loop keeps all previous descriptors readable, even
  when a later selector shortens bank zero. The saved return words
  include the caller's base frame and the suspended walker. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge SegmentOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}

structure SegmentArgs (e : Main) (v : Registers) : Prop where
  machine : v 10 = e.v 10
  reader : v 11 = e.v 2+10088
  above : v 2 ≤ v 12
  stack : e.v 2-writerDepth ≤ SegmentOp.bottom v
  floor : 96 ≤ v 2
  hi : v 12+1024+144 ≤ e.v 2
  destLo : v 2 ≤ v 13
  destHi : v 13+8+144 ≤ e.v 2
  apart : v 13+8 ≤ v 12 ∨ v 12+1024 ≤ v 13

theorem SegmentArgs.lo (args : SegmentArgs e v) : e.v 2-writerDepth ≤ v 12 :=
  Nat.le_trans args.stack (Nat.le_trans (Nat.sub_le _ _) args.above)

/-- Callers may keep operands anywhere in their own frame outside the
    64 descriptors and the output count. -/
def SegmentSaved (e : Main) (v : Registers) (m a : RAM) :=
  ∀ j, (v 2 ≤ j ∧ j < e.v 2 ∧ (j < v 12 ∨ v 12+1024 ≤ j) ∧
    (j < v 13 ∨ v 13+8 ≤ j) ∨ e.v 2+22472 ≤ j ∧ j < e.v 2+22576 ∨
    (j < e.v 2-execStackDepth ∨ e.v 2+10590 ≤ j) ∧
    (j < e.v 10+16 ∨ e.v 10+24 ≤ j)) → m j = a j

/-- CHAIN resolves its seed before the prefix selectors. Even a plural
    pop of the seed slot leaves the bytes available to the caller. -/
theorem SegmentSaved.borrow {xs : Bytes} {p : Nat} (saved : SegmentSaved e v m a)
    (valid : SegmentValid e p xs.length) (old : SourceOp.Borrow e.domain a p xs) :
    SourceOp.Borrow e.domain m p xs :=
  old.keep (valid.keep fun j stack meter => saved j (.inr (.inr ⟨stack, meter⟩)))

theorem SegmentSaved.spills (h : SegmentSaved e v m a) (args : SegmentArgs e v) :
    WalkSpills e.v m a := by
  have := args.above
  have := args.hi
  have := args.destHi
  exact fun j live => h j (by omega)

structure SegmentState (e : Main) (v : Registers) (lengths storage : Nat)
    (k : Scope) (pos : Nat) (wire : Bytes) (st : State) (m a : RAM)
    (work : Work) (calls : UInt32) (cursor : Nat) (parts : List Bytes) : Prop where
  ready : WriteState e lengths storage k pos wire st m work calls cursor
  saved : SegmentSaved e v m a
  bound : parts.length ≤ 64
  table : Descriptors e.domain m (v 12) parts (SegmentValid e)

def SegmentFailed (e : Main) (s : Cpu) (v : Registers) (pc : Nat) (a : RAM) :=
  ∃ m, PolicyOp.Answer e.text e.domain s v pc m false ∧ SegmentSaved e v m a ∧
    CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m

def SegmentResult (route : SegmentOp.Route) (e : Main) (s : Cpu) (v : Registers) (pc atWord i lengths storage : Nat)
    (k : Scope) (pos : Nat) (wire : Bytes) (st : State) (a : RAM)
    (work : Work) (calls : UInt32) (cursor : Nat) :
    Option (List Bytes × List ReleaseMachine.Bank) → Prop
  | none => SegmentFailed e s v pc a
  | some (parts, banks) => ∃ m w fuel,
      SegmentState e v lengths storage k pos wire {st with banks} m a work calls cursor parts ∧
      Live route e.domain v w pc m i parts.length ∧ Link.AtPC e.text e.domain s fuel atWord w m

theorem SegmentState.failed
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (answer : PolicyOp.Answer e.text e.domain s v pc m false) :
    SegmentFailed e s v pc a :=
  ⟨m, answer, current.saved, current.ready.kept⟩

theorem SegmentState.extend {next : State} {suffix : List Bytes}
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (args : SegmentArgs e v)
    (ready : WriteState e lengths storage k pos rest next z work calls cursor)
    (room : parts.length + suffix.length ≤ 64)
    (writes : PluralWrites v (poolBase e.v) parts.length suffix.length z m)
    (added : Descriptors e.domain z (v 12+16*parts.length) suffix (SegmentValid e)) :
    SegmentState e v lengths storage k pos rest next z a work calls cursor (parts ++ suffix) := by
  have := args.lo
  have := args.hi
  have := args.above
  have stack := args.stack
  unfold SegmentOp.bottom at stack
  have roomLeft := args.floor
  unfold PluralWrites poolBase at writes
  refine ⟨ready, fun j region => (writes j (by omega) (by omega) (by unfold SegmentOp.bottom; omega)).trans (current.saved j region),
    by rw [List.length_append]; exact room, ?_⟩
  exact (current.table.keep (fun j lo hi => writes j (by omega) (by omega) (by unfold SegmentOp.bottom; omega))
    (fun _ _ valid => valid.keep (fun j region _ => writes j (by omega) (by omega) (by unfold SegmentOp.bottom; omega)))).append added

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
