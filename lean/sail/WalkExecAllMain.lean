import WalkExecAllAdmission
import WalkExecAllState
import InputStreamPreserve

/-! Initialize the full-state invariant from preflight once. The public
  caller can use the resulting SourceExecution for any successfully
  scanned main, without a separate path witness for its byte string. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge
open ReleaseInterpreter (initialBanks)

variable {e : Main} {inv : DataInvariant} {fee cursor lengths storage : Nat}
  {s : Cpu} {a : RAM} {stream : Bytes} {defs : List Routine}

abbrev Main.initialState (e : Main) (stream : Bytes) (fee : Nat) :=
  mainState e.dir stream (e.budget.remaining.toNat-fee)

theorem Main.initialBoundary (top : e.activation = .main)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (enough : fee ≤ e.budget.remaining.toNat)
    (remaining : LiveStream e cursor stream)
    (before : AtRange e.text e.domain s e.v e.caller e.pc e.site e.start e.owner
      e.program e.dir.routines.length e.addr e.bytes (mainReader e.dir) [] [] [] a
      (bodyCost e.budget fee) (readLE e.initial 4 (e.v 10+24)).toUInt32)
    (counters : StreamCounters e.v a e.length cursor)
    (inactive : readLE a 1 (e.v 10+65) = 0)
    (hash : ∀ i, e.v 10+28 ≤ i → i < e.v 10+36 → a i = e.initial i)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial a)
    (metadata : Metadata e a (.named 1) SighashCache.empty) :
    Boundary e (.root [] 0) 0 e.dir.main (e.initialState stream fee) s a
      (bodyCost e.budget fee) (readLE e.initial 4 (e.v 10+24)).toUInt32 cursor := by
  refine ⟨by rw [top, Scope.main]; exact before, by rw [top]; exact Scope.alignedMain, Nat.sub_le _ _,
    by rw [top, Scope.main]; exact mainReader.unread parsed,
    fun _ => inactive, counters, remaining, ?_, kept, metadata⟩
  have words := ResultWords.metered (dir := e.dir) (stream := stream) (cost := 0) (ticks := 0)
    enough (Nat.zero_le _) (by simpa [bodyCost] using before.1.2.budget) hash
  exact words

/-- A handler proof has to work for every state satisfying its data
    invariant. That invariant must hold after either kind of bank setup. -/
def Main.handlers (e : Main) (svc : Link.Services) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (stream : Bytes) (fee lengths storage : Nat) :=
  ∃ inv : DataInvariant, Steps svc (e.model inv effects defs) ∧
    ∀ {s a cursor},
      Boundary e (.root [] 0) 0 e.dir.main (e.initialState stream fee) s a
        (bodyCost e.budget fee) (readLE e.initial 4 (e.v 10+24)).toUInt32 cursor →
      CallRegisters e.v a e.workspace e.width (fun _ => []) →
      readLE a 2 (e.v 2+10056) = 0 →
      MoveBanks e.domain e.v a e.workspace e.width lengths storage (initialBanks e.dir.banks) →
      PushRows e.domain e.v a e.workspace lengths storage e.dir (initialBanks e.dir.banks) →
      CursorRows e.v a e.workspace e.dir.cursorBanks (List.replicate e.dir.cursorBanks.length 0) →
      BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length e.addr
        e.bytes.length e.workspace e.width storage →
      inv (.root [] 0) 0 e.dir.main (e.initialState stream fee) a

theorem Main.run {svc : Link.Services} {effects : ReleaseControl.Effects State} {code : List ReleaseControl.Instr}
    (top : e.activation = .main)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (ready : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (handlers : e.handlers svc effects defs stream fee lengths storage)
    (entry : DequeCaller e.domain e.v e.caller e.pc) (finish : ExecFinish e.text e.site e.start)
    (scan : ReleaseControl.scan e.dir none e.dir.main Extensions.reader = .code code)
    (initial : Boundary e (.root [] 0) 0 e.dir.main (e.initialState stream fee) s a
      (bodyCost e.budget fee) (readLE e.initial 4 (e.v 10+24)).toUInt32 cursor)
    (regs : CallRegisters e.v a e.workspace e.width (fun _ => []))
    (clear : readLE a 2 (e.v 2+10056) = 0)
    (banks : MoveBanks e.domain e.v a e.workspace e.width lengths storage (initialBanks e.dir.banks))
    (rows : PushRows e.domain e.v a e.workspace lengths storage e.dir (initialBanks e.dir.banks))
    (cursors : CursorRows e.v a e.workspace e.dir.cursorBanks (List.replicate e.dir.cursorBanks.length 0))
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length e.addr
      e.bytes.length e.workspace e.width storage) :
    Link.ThroughServices e.text e.domain svc (e.result
      ((execList effects (ReleaseControl.invoke effects defs) [] 0 (e.initialState stream fee) code).bind
        finishStream)) s := by
  obtain ⟨rep, steps, install⟩ := handlers
  have live : e.live rep (.root [] 0) 0 e.dir.main (e.initialState stream fee) s :=
    ⟨_, _, _, _, initial, install initial regs clear banks rows cursors backing⟩
  have scan' : scanRange e.dir (e.model rep effects defs).definition e.dir.main.length 0
      ⟨0,0⟩ e.dir.main [] Extensions.reader = .code code := by
    change scanRange e.dir e.activation.definition _ _ _ _ _ Extensions.reader = _
    rw [top]
    exact scan
  have eq : ReleaseControl.invoke effects defs = (e.model rep effects defs).invoke := by
    rw [invoke_start parsed ready]
    change _ = invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)
    rw [top]
    rfl
  rw [eq]
  exact Main.finish (e := e) (inv := rep) (effects := effects) (defs := defs)
    top (steps.scanned (k := .root [] 0) scan' rfl live) entry finish

theorem sourceExecution {svc : Link.Services} {extra : Nat → Prop}
    {text bytes : List Nat} {domain : Nat → Prop} {v caller : Registers}
    {pc site start addr workspace slots width length origin : Nat} {program : Bytes}
    {dir : ReleaseControl.Directory} {initial : RAM} {work : Work}
    (entry : DequeCaller domain v caller pc) (finish : ExecFinish text site start)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (view : StreamView domain v initial origin length cursor stream)
    (room : origin + length < 2^64)
    (safe : StreamSafe v workspace width origin length)
    (separate : length ≠ 0 → AwayFromWorkspace workspace slots width origin length)
    (curve : Link.Curve domain initial (v 10+320) (.named 1))
    (cache : SighashCache domain v initial SighashCache.empty)
    (services : ReleaseMachine.Host → ReleaseControl.Effects State)
    (host : ReleaseMachine.Host)
    (arena : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+workspaceSize slots width < 2^64)
    (laws : ∀ owner lengths storage defs,
      definitionsUsing Extensions.reader dir = some (.ready defs) →
      let e : Main := ⟨text, domain, v, caller, pc, site, start, owner, program, dir, addr,
        bytes, workspace, width, length, initial, work, .main⟩
      BankPlan domain v dir (caller 11) program.length addr bytes.length workspace slots width
        owner storage →
      (owner ≠ 0 → extra owner) →
      e.handlers svc ((services {host with program}).located dir) defs stream fee lengths storage) :
    SourceExecution (some svc) extra text domain v caller pc site start program dir addr bytes
      (bodyCost work fee) (readLE initial 4 (v 10+24)).toUInt32 workspace slots width length cursor
      initial work (ReleaseInterpreter.runWithEffects services Extensions.reader host program stream
        work.remaining.toNat) := by
  obtain ⟨_, defs, code, valid, enough, ready, scan⟩ := preflightDecision.complete decision
  rw [parsed] at valid
  cases valid
  intro s a owner lengths storage before regs clear banks counters idle hash kept pointer table rows cursors plan disjoint protectedBytes
  let e : Main := ⟨text, domain, v, caller, pc, site, start, owner, program, dir, addr,
    bytes, workspace, width, length, initial, work, .main⟩
  have remaining : LiveStream e cursor stream := by
    refine ⟨view.remaining, ?_, ?_, ?_, ?_⟩
    · exact view.pointer.symm ▸ view.nonnull
    · change readLE initial 8 (v 10+40)+length < 2^64
      rwa [view.pointer]
    · change StreamPayload domain initial (readLE initial 8 (v 10+40)+cursor) stream
      rw [view.pointer]
      exact view.payload
    intro i lo hi
    change readLE initial 8 (v 10+40)+cursor ≤ i at lo
    change i < readLE initial 8 (v 10+40)+length at hi
    rw [view.pointer] at lo hi disjoint
    refine ⟨safe i (by omega) hi, ?_⟩
    have live : length ≠ 0 := by omega
    change i < bankBase workspace width owner ∨
      bankBase workspace width owner+storageBytes dir ≤ i
    unfold bankBase
    split
    · rename_i zero
      have capacity : storageBytes dir ≤ slots*width := by
        cases plan with
        | resident fits => exact fits
        | allocated nz _ => contradiction
      have := separate live
      unfold AwayFromWorkspace workspaceSize at this
      unfold residentBase
      omega
    rename_i nz
    have := disjoint nz live
    omega
  have boundary := Main.initialBoundary (e := e) rfl parsed enough remaining before counters idle hash kept
    ⟨ActiveCurve.initial curve pointer, cache.keep (fun i lo hi => pointer.records i lo (by omega)),
      pointer.fixed, table⟩
  have run := Main.run (e := e) rfl parsed ready (laws owner lengths storage defs ready plan protectedBytes) entry finish scan
    boundary regs clear banks rows cursors (plan.backing arena apart gap endPtr)
  unfold ReleaseInterpreter.runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready, scan]
  exact run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
