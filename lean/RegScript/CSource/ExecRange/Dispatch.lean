import RegScript.ReleaseControl.Admission
import RegScript.CSourceCharge
import RegScript.CSourceReleaseHeader
import RegScript.CSourceReleaseEffects
import RegScript.CSource.Bank.Framing
import RegScript.CSourceExecuteControlEnter
import RegScript.ReleaseReplay
import RegScript.ReleaseInterpreter

/-! Execution of a preflight-admitted header. The physical reader supplies
the operand span and the public C header supplies the debit, dispatch and
handler arms. The walker controls the borrowed frame and ordinal slots. -/
namespace RegScript.CSource.ReleaseExecHeader
open ReleaseControl (Atom Frame Directory Invoke Effects)
open ReleaseReplay (Action)
open ReleaseControl (Bytes)

set_option linter.unusedSimpArgs false

private def batchEffects (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) :
    ReleaseBatch.Effects σ :=
  {debit := e.debit, peek := e.peek, move := e.move, write := e.write, dispatch := e.dispatch,
   call := call ords ifs}

/-- Project the admitted batch call from its native byte replay. -/
private def batch (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (d : Directory) (tail : Bytes) (s : σ) : Option σ :=
  (ReleaseBatch.replayFrame (batchEffects e call ords ifs) (ReleaseControl.arities d) d.cursorBanks
    tail s).map Prod.fst

private theorem batch_eq (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (d : Directory) (definition : Option Nat) (loops : Nat) (h : UInt8) (tail rest : Bytes)
    (b : ReleaseBatch.Batch) (s : σ)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.batch b) rest)) :
    batch e call ords ifs d tail s = ReleaseControl.runAtom e call ords ifs offset s (.batch b) := by
  unfold batch
  rw [ReleaseBatch.admitted_eq (batchEffects e call ords ifs) s
    (ReleaseControl.batch_wire d definition loops h tail rest b got)]
  cases act : ReleaseBatch.execute (batchEffects e call ords ifs) b s <;>
    simp [ReleaseControl.runAtom, ReleaseControl.callEffects, batchEffects] at act ⊢ <;> exact act.symm

/-- Operations supplied by the declared machine. The ordinary service
executes the translated C opcode switch, with the current host callbacks
and the position of this header in the immutable program. -/
def machineEffects (host : ReleaseMachine.Host) : Effects ReleaseMachine.State :=
  {ReleaseInterpreter.effects host with
    source := fun ords sel => MemoryServices.source ords.head? sel
    write := fun dst v s => (MemoryServices.write dst v s).map Prod.snd
    ordinary := ReleaseMachine.sourceOrdinary host
    bank := fun ords dst kind id age s =>
      (DeclaredBankOps.bankOp ords.head? dst kind id age s).map Prod.snd}

theorem machineEffects_eq (host : ReleaseMachine.Host) :
    machineEffects host = ReleaseInterpreter.effects host := by
  have ordinary : ReleaseMachine.sourceOrdinary host = ReleaseMachine.ordinary host :=
    funext fun os => funext fun pc => funext fun h => ReleaseMachine.sourceOrdinary_eq host os pc h
  simp [machineEffects, ordinary, ReleaseInterpreter.effects, MemoryServices.source_eq,
    MemoryServices.write_eq, DeclaredBankOps.bankOp_eq]
  exact ⟨rfl,rfl⟩

/-- The action of the imported execution arm. Atoms receive the machine
after the header debit and dispatch. A batch consumes its original bytes.
A direct call inherits both active caller depths. -/
def execute (e : Effects σ) (call : Invoke σ) (d : Directory) (ords : List Nat)
    (ifs pc : Nat) (header : UInt8) (tail : Bytes) (s : σ) (f : Frame) : Option (Action σ) := do
  let s ← HeaderProgram.selected.dispatch.paid e.debit e.dispatch s
  match f with
  | .special (.call dir) _ =>
    let depth := ifs + ords.length
    let (_,working) ← ReleaseBatch.directArgs (batchEffects e call ords ifs)
      (ReleaseControl.arities d) d.cursorBanks tail s
    let reply ← HeaderProgram.selected.call.finish d.routines.length dir.target.id depth ords.length
      (fun routine total repeats => call ords (total - repeats) routine.val working)
    let result ← reply
    return .atom (match dir.restore with
      | none => result
      | some mask => e.restore mask s result)
  | .special (.bank ..) _ =>
    let k :: bytes := tail | none
    let dst := header.toNat &&& HeaderProgram.selected.dispatch.mask
    let (op,dest) := HeaderProgram.selected.bank.arguments k.toNat dst
    let .special (.bank _ _ id age) _ ← DeclaredBankOps.executionOperands d.cursorBanks dest op bytes | none
    return .atom (← HeaderCompletion.execute HeaderProgram.selected.bank.result
      (e.bank ords dest op id age s))
  | .special (.batch _) _ =>
    return .atom (← HeaderCompletion.execute HeaderProgram.selected.batch.result
      (batch e call ords ifs d tail s))
  | .special (.ordinary ..) _ => none
  | .ordinary (.op _ rest) =>
    return .atom (← e.ordinary ords pc header (tail.take (tail.length - rest.length)) s)
  | .ordinary (.loop count body _) =>
    let length := HeaderProgram.selected.loop.charge count.toNat body.length
    return .loop (← Charge.repeatDebit e.debit length s)
  | .ordinary (.branch selector _ _ _ _) =>
    let (value,changed) ← e.source ords selector s
    return .branch (← FrameBranch.IR.packedCondition FrameBranch.code selector value) changed
  | .ordinary .success => none

theorem execute_eq (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Option Nat)
    (loops : Nat) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes) (s : σ)
    (f : Frame) (decoded : ReleaseControl.frame d definition loops h tail = some f) :
    execute e call d ords ifs pc h tail s f = ReleaseReplay.enter e call ords ifs pc h s f := by
  unfold execute ReleaseReplay.enter
  rw [HeaderProgram.selected_eq]
  dsimp only [HeaderProgram.program]
  rw [HeaderDispatch.paid_eq]
  change ((e.debit 1 s).map e.dispatch).bind _ = (e.debit 1 s).bind _
  rw [Option.bind_map]
  congr 1; funext paid
  rw [Function.comp_apply]
  cases f with
  | special atom rest =>
    cases atom with
    | ordinary head args => exact (ReleaseControl.no_special_ordinary decoded).elim
    | call id =>
      have valid := ReleaseControl.call_bound d definition loops h tail rest id decoded
      obtain ⟨banks,_,record⟩ := ReleaseControl.call_wire decoded
      dsimp only
      simp only [ReleaseBatch.directArgs_eq _ _ record,Option.bind_map,Function.comp_apply,
        HeaderInvoke.finish_eq valid,Nat.add_sub_cancel,ReleaseControl.runAtom,
        ReleaseControl.runDirect,ReleaseControl.callEffects,batchEffects,
        bind,Option.bind_assoc,Option.bind_some,pure,banks]
      rfl
    | bank dst kind id age =>
      obtain ⟨k,bs,rfl,rfl,rfl,range,parsed⟩ := ReleaseControl.bank_wire decoded
      have nibble := Nat.mod_lt h.toNat (by decide : 0 < 16)
      rw [← Reader.start_unread bs,← BankScan.operands_eq (Reader.start_live bs) _ _ nibble,
        ← DeclaredBankOps.same_operands _ _ _ nibble range.1 range.2] at parsed
      have dst := (Prod.mk.inj (HeaderDispatch.split_eq h)).2
      simp only [HeaderBank.arguments_eq,dst,parsed,bind,Option.bind_some,
        HeaderCompletion.execute_eq HeaderBank.result_eq]
      rfl
    | batch b =>
      dsimp only
      rw [HeaderCompletion.execute_eq HeaderBatch.result_eq,
        batch_eq e call ords ifs d definition loops h tail rest b _ decoded]
  | ordinary f =>
    cases f with
    | success => rfl
    | op args rest => simp only [ReleaseControl.ordinary_bytes decoded]
    | loop count body rest =>
      cases body <;> simp [HeaderControl.charge_eq, Charge.repeatDebit_eq, guard, VM.units, failure]
    | branch cond width yes no rest =>
      dsimp only
      cases hs : e.source ords cond (e.dispatch paid) with
      | none => rfl
      | some res =>
        obtain ⟨xs,s'⟩ := res
        simp only [bind, hs, Option.bind_some, FrameBranch.code_eq, FrameBranch.IR.packedCondition_eq]
        rfl

/-- Read the actual physical header, then obtain the payload effect and
range decision. A marker is observed by the preceding structural pass
before a body enters execution. -/
def observe (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Option Nat)
    (loops : Nat) (ords : List Nat) (ifs : Nat) (mem : Bytes) (r : Reader) (s : σ) :
    Option (Frame × Action σ) := do
  let (h,after) ← Reader.byte? mem r
  let f ← ReleaseHeader.operands d definition loops h mem after
  return (f, ← execute e call d ords ifs r.pos h (after.unread mem) s f)

theorem observe_eq (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Option Nat)
    (loops : Nat) (ords : List Nat) (ifs : Nat) (mem : Bytes) (r : Reader) (s : σ)
    {max : Nat} (live : r.Live mem max) (narrow : max < 2^32) :
    observe e call d definition loops ords ifs mem r s =
      match r.unread mem with
      | [] => none
      | h::tail => do
        let f ← ReleaseControl.frame d definition loops h tail
        return (f, ← ReleaseReplay.enter e call ords ifs r.pos h s f) := by
  unfold observe
  rw [PolicyRead.byte_step live]
  cases xs : r.unread mem with
  | nil => rfl
  | cons h tail =>
    have one : 1 ≤ r.len-r.pos := by rw [← Reader.unread_length live, xs]; simp
    have after : (r.skip 1).unread mem = tail := by rw [Reader.unread_skip, xs]; rfl
    simp only [List.head?_cons, Option.map_some, bind, Option.bind_some, after,
      ReleaseHeader.operands_eq d definition loops (Reader.skip_live live one) narrow h]
    cases decoded : ReleaseControl.frame d definition loops h tail with
    | none => rfl
    | some f =>
      simp [execute_eq e call d definition loops ords ifs r.pos h tail s f decoded]

end RegScript.CSource.ReleaseExecHeader
