import InputStreamPayload
import WalkExecAllFrames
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

abbrev DataInvariant := Scope → Nat → Bytes → State → RAM → Prop

/-- Dispatch consults the rows installed by preflight. The input
    spans stay fixed while the stream counters move forward. -/
structure Metadata (e : Main) (a : RAM) : Prop where
  pointer : InputFields e.v a e.initial
  table : ∀ defs, definitionsUsing frame e.dir = some (.ready defs) →
    RoutineTable e.domain e.v a e.program (e.caller 11) e.addr e.bytes e.dir defs

theorem Metadata.keep {e : Main} {a z : RAM} (h : Metadata e a)
    (ptr : InputFields e.v z a)
    (rows : TableIntact e.v z a) : Metadata e z := by
  refine ⟨fun i field => (ptr i field).trans (h.pointer i field), ?_⟩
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
  walk : AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner e.program
    e.dir.routines.length e.addr e.bytes (k.reader e.dir pos wire) [] k.saved k.ids a work calls
  root : k.inMain
  bound : st.remaining ≤ e.budget.remaining.toNat
  head : (k.reader e.dir pos wire).rest e.program = wire
  idle : Inactive e.v a k.ids
  stream : StreamCounters e.v a e.length cursor
  remaining : LiveStream e cursor st.stream
  words : ResultWords e.v e.initial e.budget st a
  kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial a
  metadata : Metadata e a

def Main.live (e : Main) (inv : DataInvariant) (k : Scope) (pos : Nat)
    (wire : Bytes) (st : State) (s : Cpu) :=
  ∃ a work calls cursor, Boundary e k pos wire st s a work calls cursor ∧ inv k pos wire st a

abbrev Main.result (e : Main) (answer : Option State) (s : Cpu) :=
  ResultAtFree e.text e.domain s e.v e.caller e.pc e.site e.owner e.workspace e.width
    (storageBytes e.dir) e.initial e.budget answer

def Main.model (e : Main) (inv : DataInvariant) (effects : ReleaseControl.Effects State)
    (defs : List Routine) : Model :=
  ⟨e.text, e.domain, e.dir, none, effects, ReleaseControl.invoke effects defs,
    e.live inv, e.result none⟩

def finishStream (st : State) : Option State := do
  guard st.stream.isEmpty
  return st

variable {e : Main} {k : Scope} {pos cursor : Nat} {wire : Bytes}
  {s : Cpu} {a : RAM} {work : Work} {calls : UInt32} {st : State} {inv : DataInvariant}

theorem Boundary.balance (h : Boundary e k pos wire st s a work calls cursor) :
    work.remaining.toNat = st.remaining :=
  h.walk.1.2.budget.balance.symm.trans h.words.remaining

theorem Boundary.close (h : Boundary e (.root [] 0) pos [] st s a work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (finish : ExecFinish e.text e.site e.start) :
    e.result (finishStream st) s := by
  obtain ⟨z, _, _, writes, done⟩ :=
    h.walk.1.complete finish entry rfl rfl h.stream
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

theorem Main.finish {defs : List Routine} {effects : ReleaseControl.Effects State}
    {out : Option State}
    (run : Run (e.model inv effects defs) s out (e.live inv (.root [] 0) pos []))
    (entry : DequeCaller e.domain e.v e.caller e.pc) (finish : ExecFinish e.text e.site e.start) :
    Link.ThroughMemory e.text e.domain (e.result (out.bind finishStream)) s := by
  apply Link.ThroughMemory.map run
  intro t result
  cases out with
  | none => exact result
  | some u =>
    change e.live inv (.root [] 0) pos [] u t at result
    obtain ⟨_, _, _, _, boundary, _⟩ := result
    exact boundary.close entry finish

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
