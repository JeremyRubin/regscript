import WalkExecAllArguments
import WalkExecAllBank

/-! Separate funded calls from the linked bank dispatcher.
  A failed record debit exits through the linked cleanup path and
  does not require a hypothesis about argument handling. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier BatchId CSource.Charge Native.Execute

variable {svc : Link.Services} {e : Main} {k : Scope} {pos cursor fee : Nat} {b id arity kind : UInt8}
  {bs next rest : Bytes} {s : Cpu} {a z : RAM} {w : Registers} {work : Work} {calls : UInt32}
  {st : State} {inv : DataInvariant} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {l : Site} {policy take reader byte slice product bank : Nat} {atom : ReleaseControl.Atom}
  {args : List Arg}

variable {lengths storage loops : Nat} {tail : Bytes}

abbrev CellStep (e : Main) (lengths storage : Nat) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (k : Scope) (pos : Nat) (tail rest : Bytes)
    (atom : ReleaseControl.Atom) (st : State) (s : Cpu) :=
  let inv := invariant e (Cells e lengths storage)
  Run (e.model inv effects defs) s
    (runAtom effects (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length))
      k.ids k.ifs pos (dispatchState st) atom)
    (e.live inv k (pos+1+tail.length-rest.length) rest)

def CallBody (svc : Link.Services) (e : Main) (lengths storage : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) (l : Site) : Prop :=
  ∀ {k pos b id arity bs args next atom rest st s a z work calls cursor w},
    (arities e.dir)[UInt8.toNat id]? = some arity →
    readArgs e.dir.cursorBanks.length arity.toNat bs = some (args,next) →
    AfterRecord e.dir id args next b atom rest →
    (b = 0x5e → e.activation = .main) →
    Paid e (invariant e (Cells e lengths storage)) k pos b (id::bs) st s a z work calls cursor w →
    (b = 0x5d → (dispatchState st).remaining ≠ 0) →
    Arguments e l defs k pos b id arity bs (dispatchState st) s a (Batch.unitCost work) (calls+1) →
    let inv := invariant e (Cells e lengths storage)
    ServiceRun svc (e.model inv effects defs) s
      (runAtom effects (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length))
        k.ids k.ifs pos (dispatchState st) atom)
      (e.live inv k (pos+1+(id::bs).length-rest.length) rest)

def BankBody (e : Main) (lengths storage : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) (bankPC : Nat) : Prop :=
  ∀ {k pos b kind bs id age rest st s a z work calls cursor w m},
    b.toNat / 16 = 11 → b.toNat % 16 < 15 → 64 ≤ kind.toNat ∧ kind.toNat ≤ 166 →
    bankFrame e.dir.cursorBanks (b.toNat%16) kind.toNat bs =
      some (.special (.bank (b.toNat%16) kind.toNat id age) rest) →
    Paid e (invariant e (Cells e lengths storage)) k pos b (kind::bs) st s a z work calls cursor w →
    BeforeArgs e.v m a →
    PackedEntry e 565 bankPC k pos b kind bs s w m (Batch.unitCost work) (calls+1) →
    CellStep e lengths storage effects defs k pos (kind::bs) rest
      (.bank (b.toNat%16) kind.toNat id age) st s

theorem CallBody.step (call : CallBody svc e lengths storage effects defs l)
    (banks : BankBody e lengths storage effects defs bank)
    (address : e.addr = 0x1bca0)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (guard : Batch.Guard (loadLinked e.text 0) l)
    (invoke : Batch.Invoke e.text l) (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (inputs : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (ready : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (meter : UnitDispatch effects)
    (read : Extensions.reader e.dir e.activation.definition loops b tail = some (.special atom rest)) :
    ServicePaidStep svc e (invariant e (Cells e lengths storage)) effects defs k pos b tail
      (fun u => runAtom effects
        (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs pos u atom)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+tail.length-rest.length) rest) := by
  have top : b = 0x5e → e.activation = .main := by
    intro restore
    subst b
    have main := restore_main read
    cases act : e.activation with
    | main => rfl
    | routine => simp [act, Activation.definition] at main
  cases decodeSpecial (routineFrame read (by simp)) with
  | call lookup args after =>
    intro st s a z work calls cursor w paid
    have run := paid.arguments code guard invoke execute entry inputs decision parsed ready
      lookup after.header top
    split at run
    · rename_i short
      have fail := after.reject
        (call := invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length))
        (k := k) (pos := pos) (st := dispatchState st)
        meter (by simp [invokeRecord, recordArgs, short])
      simp only [fail]
      exact Link.ThroughServices.done run
    rename_i enough
    exact call lookup args after top paid (fun batch depleted => enough ⟨batch, depleted⟩) run
  | bank family dst range operand =>
    intro st s a z work calls cursor w paid
    obtain ⟨m, writes, hit⟩ := paid.enterPacked address packed entry space family
      (bankRoute range) (by decide) (fun _ => dst) (overlong_route (bankRoute range) (by decide) _)
    exact (banks family dst range operand paid writes hit).services

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
