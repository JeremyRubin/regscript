import WalkPreflightReady

/-! Both inlined scans set up the same arguments. Retain the caller's
  callee-saved registers across a whole sequence of calls. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}

def prepare (op : Alu) (w : Registers) :=
  let off := op.plus 12288 (2^64-1728)
  let t := put (put (put w 11 (op.plus 0 1)) 10 12288) 10 off
  put (put t 12 (op.plus (w 2) off)) 10 (op.plus (w 8) 0)

def invoked (site : Nat) (w : Registers) :=
  put (prepare rv w) 1 (address (site+7))

structure Invoke (code : List Insn) (site start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 7 site w =
    runSegment code op 2 (site+5) (prepare op w)
  call : Replay.callTarget code (site+5) = some (address start)

structure CallerRegs (v r : Registers) : Prop where
  fits : ∀ i, r i < 2^64
  sp : r 2 = v 2
  machine : r 8 = v 10
  state : v 12 = v 2+10560

theorem Invoke.enter (code : Invoke (loadLinked text 0) site start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w a) :
    Link.AtPC text domain s (fuel+7) start (invoked site w) a := by
  apply hit.then_tail image (by decide)
  rw [code.setup, Replay.direct_call code.call]
  rfl

private theorem savedArgs (op : Alu) (w : Registers) (link : Nat) :
    Restores w (put (prepare op w) 1 link) := by
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
  simp only [prepare, put, ne, free, ↓reduceIte]

theorem kept (same : Restores r w) : Restores r (invoked site w) :=
  fun i ne quiet => (savedArgs rv w _ i ne quiet).trans (same i ne quiet)

theorem CallerRegs.args (caller : CallerRegs v r) (same : Restores r w)
    (stack : Stack domain v) : Args v (invoked site w) := by
  have values (op : Alu) (link : Nat) :
      let t := put (prepare op w) 1 link
      t 10 = op.plus (w 8) 0 ∧ t 12 = op.plus (w 2) (op.plus 12288 (2^64-1728)) :=
    ⟨rfl,rfl⟩
  obtain ⟨machine, state⟩ := values rv (address (site+7))
  refine ⟨(kept same 2 (by decide) rfl).trans caller.sp, ?_, ?_⟩
  · exact machine.trans ((show rv.plus (w 8) 0 = w 8 from Nat.mod_eq_of_lt
      (by rw [same 8 (by decide) rfl]; exact caller.fits 8)).trans
      ((same 8 (by decide) rfl).trans caller.machine))
  have := stack.room
  have := caller.state
  refine state.trans ?_
  rw [same 2 (by decide) rfl, caller.sp, show rv.plus 12288 (2^64-1728) = 10560 by decide,
    caller.state]
  exact Nat.mod_eq_of_lt (by omega)

theorem CallerRegs.physical (caller : CallerRegs v r)
    (same : Restores r w) (entry : Ready s w (ptr pc)) : ∀ i, w i < 2^64 := by
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word, eq, _⟩ := entry.gprs ⟨i-1, by omega⟩
    change word.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  have quiet : volatile i = false := by simp [volatile]; omega
  rw [same i (by omega) quiet]
  exact caller.fits i

theorem Invoke.step (code : Invoke (loadLinked text 0) site start)
    (scanner : Code text bytes addr start) (caller : CallerRegs v r)
    (mem : Memory domain v p addr bytes wire m) (data : Directory domain v m d p dir current)
    (hit : Link.AtPC text domain s fuel site w a) (saved : Restores r w)
    (same : ScanChanges v a m) (state : ScanState v a st) (ok : Valid wire.length st) :
    ∃ cpu, Link.Runs text (fuel+7) s cpu ∧ Args v (invoked site w) ∧
      Reply text domain cpu (invoked site w) (site+7) a wire ((grammar Extensions.reader dir current).step wire st) := by
  obtain ⟨cpu, run, entry, ram⟩ := code.enter scanner.headers.image hit
  have args := caller.args (site := site) saved mem.state
  exact ⟨cpu, run, args, scanner.ready mem data args same state ok entry ram
    (caller.physical (kept saved) entry) rfl rfl⟩

def statusCode : Wire.PreflightResult → Nat
  | .malformed => 0
  | .complete => 1
  | .marker => 2

def post (v : Registers) (a : RAM) (size value : Nat) :
    Wire.PreflightResult ⊕ State → Prop
  | .inl status => value = statusCode status
  | .inr next => value = 3 ∧ Valid size next ∧ ScanState v a next

private theorem unpack {answer : Wire.PreflightResult ⊕ State}
    (out : Reply text domain s w pc a wire answer) :
    ∃ z cost t, Preserved w t ∧ Link.AtPC text domain s cost pc t z ∧
      ScanChanges w z a ∧ post w z wire.length (t 10) answer := by
  cases answer with
  | inl status =>
    cases status <;>
      obtain ⟨z, ⟨cost, t, abi, value, hit⟩, changes⟩ := out <;>
      exact ⟨z, cost, t, abi, hit, changes, value⟩
  | inr next =>
    obtain ⟨valid, z, ⟨cost, t, abi, value, hit⟩, fields, changes⟩ := out
    exact ⟨z, cost, t, abi, hit, changes, value, valid, fields⟩

theorem Invoke.returned (code : Invoke (loadLinked text 0) site start)
    (scanner : Code text bytes addr start) (caller : CallerRegs v r)
    (mem : Memory domain v p addr bytes wire m) (data : Directory domain v m d p dir current)
    (hit : Link.AtPC text domain s fuel site w a) (saved : Restores r w)
    (same : ScanChanges v a m) (state : ScanState v a st) (ok : Valid wire.length st) :
    ∃ cost t z, Link.AtPC text domain s cost (site+7) t z ∧ Restores r t ∧
      ScanChanges v z m ∧ post v z wire.length (t 10) ((grammar Extensions.reader dir current).step wire st) := by
  obtain ⟨cpu, trace, args, out⟩ := code.step scanner caller mem data hit saved same state ok
  obtain ⟨z, cost, t, abi, ⟨last, steps, entry, ram⟩, changes, effect⟩ := unpack out
  refine ⟨_, t, z, ⟨last, trace.append steps, entry, ram⟩,
    fun i ne quiet => (abi i quiet).trans (kept saved i ne quiet),
    (args.changes changes).trans same, ?_⟩
  cases move : (grammar Extensions.reader dir current).step wire st with
  | inl tag => rw [move] at effect; exact effect
  | inr next =>
    rw [move] at effect
    obtain ⟨value, valid, fields⟩ := effect
    exact ⟨value, valid, args.symm.rebase fields⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
