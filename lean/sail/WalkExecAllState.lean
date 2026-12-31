import WalkExecAllSighashCache
import InputStreamPayload
import WalkExecAllFrames
import WalkExecCursor
import WalkExecAllRange
import WalkExecSourceMain
import WalkExecResultMetered

/-! The release state at an instruction boundary determines both
  the unpaid stream suffix and the five receipt words. The data
  invariant supplies the operand and storage facts for the handlers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge Native.Execute

structure Main where
  text : List Nat
  domain : Nat → Prop
  v : Registers
  caller : Registers
  pc : Nat
  site : Nat
  start : Nat
  owner : Nat
  program : Bytes
  dir : ReleaseControl.Directory
  addr : Nat
  bytes : List Nat
  workspace : Nat
  width : Nat
  length : Nat
  initial : RAM
  budget : Work
  activation : Activation

abbrev DataInvariant := Scope → Nat → Bytes → State → RAM → Prop

/-- A named curve has no borrowed bytes. An explicit descriptor may
    occupy any subrange of the original program. -/
def DescriptorSafe (e : Main) (a : RAM) :=
  ∀ i, readLE a 8 (e.v 10+328) ≤ i →
    i < readLE a 8 (e.v 10+328)+readLE a 8 (e.v 10+336) →
    CallerByte e.v e.workspace e.width i ∧
      (i < bankBase e.workspace e.width e.owner ∨
        bankBase e.workspace e.width e.owner+storageBytes e.dir ≤ i)

structure ActiveCurve (e : Main) (a : RAM) (d : VM.Domain) : Prop where
  curve : Link.Curve e.domain a (e.v 10+320) d
  fields : DescriptorSafe e a

theorem ActiveCurve.keep {e : Main} {a z : RAM} {d : VM.Domain}
    (h : ActiveCurve e a d)
    (same : ∀ i, e.v 10+320 ≤ i → i < e.v 10+344 → z i = a i)
    (caller : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) a z) :
    ActiveCurve e z d := by
  refine ⟨h.curve.keep (fun i lo hi => same i lo hi) ?_, ?_⟩
  · intro i lo hi
    obtain ⟨live, away⟩ := h.fields i lo hi
    exact caller i live away
  have pointer : readLE z 8 (e.v 10+328) = readLE a 8 (e.v 10+328) :=
    read_same _ _ (fun i lo hi => same i (by omega) (by omega))
  have size : readLE z 8 (e.v 10+336) = readLE a 8 (e.v 10+336) :=
    read_same _ _ (fun i lo hi => same i (by omega) (by omega))
  unfold DescriptorSafe
  rw [pointer, size]
  exact h.fields

theorem ActiveCurve.initial {e : Main} {a : RAM}
    (input : Link.Curve e.domain e.initial (e.v 10+320) (.named 1))
    (setup : StartupFields e.v a e.initial) :
    ActiveCurve e a (.named 1) := by
  have zero : readLE e.initial 8 (e.v 10+336) = 0 := input.fields.2.2
  have current : Link.Curve e.domain a (e.v 10+320) (.named 1) := by
    apply input.keep (fun i lo hi => setup.records i (by omega) hi)
    intro i lo hi
    change readLE e.initial 8 (e.v 10+328) ≤ i at lo
    change i < readLE e.initial 8 (e.v 10+328)+readLE e.initial 8 (e.v 10+336) at hi
    rw [zero] at hi
    omega
  refine ⟨current, ?_⟩
  have empty : readLE a 8 (e.v 10+336) = 0 := current.fields.2.2
  intro i lo hi
  rw [empty] at hi
  omega

/-- Dispatch consults the rows installed by preflight. The input
    spans stay fixed while the stream counters move forward. -/
structure Metadata (e : Main) (a : RAM) (d : VM.Domain) (c : CSource.Sighash.Cache) : Prop where
  active : ActiveCurve e a d
  cache : SighashCache e.domain e.v a c
  pointer : InputFields e.v a e.initial
  table : ∀ defs, definitionsUsing Extensions.reader e.dir = some (.ready defs) →
    RoutineTable e.domain e.v a e.program (e.caller 11) e.addr e.bytes e.dir defs

theorem Metadata.keep {e : Main} {a z : RAM} {d next : VM.Domain}
    {c cache : CSource.Sighash.Cache} (h : Metadata e a d c)
    (ptr : InputFields e.v z a)
    (rows : TableIntact e.v z a) (active : ActiveCurve e z next)
    (current : SighashCache e.domain e.v z cache) : Metadata e z next cache := by
  refine ⟨active, current, fun i field => (ptr i field).trans (h.pointer i field), ?_⟩
  intro defs ready
  obtain ⟨mem, data, recorded, same⟩ := h.table defs ready
  exact ⟨mem, data, recorded, rows.trans same⟩

/-- The unread suffix is recorded against the caller's original RAM.
    CallerBytes transfers it to the current RAM on demand. -/
structure LiveStream (e : Main) (cursor : Nat) (xs : Bytes) : Prop where
  size : e.length = cursor + xs.length
  nonnull : e.length ≠ 0 → readLE e.initial 8 (e.v 10+40) ≠ 0
  room : readLE e.initial 8 (e.v 10+40) + e.length < 2^64
  payload : StreamPayload e.domain e.initial (readLE e.initial 8 (e.v 10+40)+cursor) xs
  safe : ∀ i, readLE e.initial 8 (e.v 10+40)+cursor ≤ i →
    i < readLE e.initial 8 (e.v 10+40)+e.length →
    CallerByte e.v e.workspace e.width i ∧
      (i < bankBase e.workspace e.width e.owner ∨
       bankBase e.workspace e.width e.owner+storageBytes e.dir ≤ i)

structure Boundary (e : Main) (k : Scope) (pos : Nat) (wire : Bytes)
    (st : State) (s : Cpu) (a : RAM) (work : Work) (calls : UInt32) (cursor : Nat) : Prop where
  walk : AtCursor e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
    e.dir.routines.length e.addr e.bytes (k.reader e.activation e.dir pos wire) e.activation.stack (k.saved e.activation) k.ids a work calls
  root : k.aligned e.activation
  bound : st.remaining ≤ e.budget.remaining.toNat
  head : (k.reader e.activation e.dir pos wire).rest e.program = wire
  idle : Inactive e.v a k.ids
  stream : StreamCounters e.v a e.length cursor
  remaining : LiveStream e cursor st.stream
  words : ResultWords e.v e.initial e.budget st a
  kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial a
  metadata : Metadata e a st.curve st.cache

def Main.live (e : Main) (inv : DataInvariant) (k : Scope) (pos : Nat)
    (wire : Bytes) (st : State) (s : Cpu) :=
  ∃ a work calls cursor, Boundary e k pos wire st s a work calls cursor ∧ inv k pos wire st a

abbrev Main.result (e : Main) (answer : Option State) (s : Cpu) :=
  ResultAtFree e.text e.domain s e.v e.caller e.pc e.site e.owner e.workspace e.width
    (storageBytes e.dir) e.initial e.budget answer

def Activation.definition : Activation → Option Nat
  | .main => none
  | .routine first .. => some first

def Main.model (e : Main) (inv : DataInvariant) (effects : ReleaseControl.Effects State)
    (defs : List Routine) : Model :=
  ⟨e.text, e.domain, e.dir, e.activation.definition, effects, invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length),
    e.live inv, e.result none⟩

def finishStream (st : State) : Option State := do
  guard st.stream.isEmpty
  return st

variable {e : Main} {k : Scope} {pos cursor : Nat} {wire : Bytes}
  {s : Cpu} {a : RAM} {work : Work} {calls : UInt32} {st : State} {inv : DataInvariant}

theorem Boundary.balance (h : Boundary e k pos wire st s a work calls cursor) :
    work.remaining.toNat = st.remaining :=
  h.walk.1.2.budget.balance.symm.trans h.words.remaining

theorem Boundary.close (top : e.activation = .main) (h : Boundary e (.root [] 0) pos [] st s a work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (finish : ExecFinish e.text e.site e.start) :
    e.result (finishStream st) s := by
  have walk := h.walk
  rw [top] at walk
  obtain ⟨z, _, _, writes, done⟩ :=
    AtWalk.complete (cur := (Scope.root [] 0).reader .main e.dir pos []) walk.1 finish entry rfl rfl h.stream
  have keep : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial z := by
    intro i byte away
    have := byte.stack
    exact (writes i (by omega)).trans (h.kept i byte away)
  have len := h.remaining.size
  cases rest : st.stream with
  | nil =>
    rw [rest, List.length_nil, Nat.add_zero] at len
    rw [show finishStream st = some st by simp [finishStream, rest, guard]]
    refine ⟨z, by simpa [len] using done, keep, ?_⟩
    intro u eq
    cases eq
    have := entry.top
    have := entry.machine
    have := entry.high
    exact h.words.keep fun i lo hi => writes i (by omega)
  | cons b tail =>
    rw [rest, List.length_cons] at len
    have short : cursor ≠ e.length := by omega
    rw [show finishStream st = none by simp [finishStream, rest, guard, failure]]
    exact ⟨z, by simpa [short] using done, keep, by simp⟩

theorem Main.finish {svc : Link.Services} {defs : List Routine} {effects : ReleaseControl.Effects State}
    {out : Option State}
    (top : e.activation = .main) (run : ServiceRun svc (e.model inv effects defs) s out (e.live inv (.root [] 0) pos []))
    (entry : DequeCaller e.domain e.v e.caller e.pc) (finish : ExecFinish e.text e.site e.start) :
    Link.ThroughServices e.text e.domain svc (e.result (out.bind finishStream)) s := by
  apply Link.ThroughServices.map run
  intro t result
  cases out with
  | none => exact result
  | some u =>
    change e.live inv (.root [] 0) pos [] u t at result
    obtain ⟨_, _, _, _, boundary, _⟩ := result
    exact boundary.close top entry finish

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
