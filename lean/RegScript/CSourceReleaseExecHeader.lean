import RegScript.CSourceReleaseHeader
import RegScript.CSourceReleaseEffects
import RegScript.CSourceDeclaredBankOps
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

/-- Every successful batch frame comes from the original post-kind bytes.
The execution replay can therefore reuse the immutable C payload. -/
theorem bank_not_batch (dst kind : Nat) (args : Bytes) (b : ReleaseBatch.Batch)
    (rest : Bytes) : ReleaseControl.bankFrame dst kind args ≠ some (.special (.batch b) rest) := by
  by_cases dstOk : dst < 15
  · by_cases extended : kind ≥ 0xa0
    all_goals by_cases age : kind / 16 = 4 || (kind = 0xa0 || kind = 166)
    all_goals cases args with
    | nil => simp [ReleaseControl.bankFrame, guard, dstOk, extended, age]
    | cons x xs =>
      cases xs <;> simp [ReleaseControl.bankFrame, guard, dstOk, extended, age, Option.bind_eq_some_iff] <;>
        split <;> simp [Option.bind_eq_some_iff]
  · simp [ReleaseControl.bankFrame, guard, dstOk, failure]

theorem batch_wire (d : Directory) (definition : Bool) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (b : ReleaseBatch.Batch)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.batch b) rest)) :
    ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) (tail.drop 1) =
      some (b,rest) := by
  unfold ReleaseControl.frame at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  · cases tail with
    | nil => contradiction
    | cons k args =>
      simp only [List.drop_succ_cons, List.drop_zero]
      dsimp only at got
      split at got
      · cases got
      · split at got
        · cases read : ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) args with
          | none => simp [read, Option.bind_eq_some_iff] at got
          | some q =>
            obtain ⟨x,rr⟩ := q
            simp [read, Option.bind_eq_some_iff] at got
            simp [got.2.1,got.2.2]
        · split at got
          · simp [bind, Option.bind_eq_some_iff] at got
          · split at got
            · exact False.elim (bank_not_batch _ _ _ _ _ got)
            · split at got <;> simp [bind, Option.bind_eq_some_iff] at got

private def batchEffects (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) :
    ReleaseBatch.Effects σ :=
  {debit := e.debit, peek := e.peek, write := e.write, dispatch := e.dispatch,
   call := fun id o => call (o :: ords) ifs id}

/-- Project the admitted batch call from its native byte replay. -/
private def batch (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (d : Directory) (tail : Bytes) (s : σ) : Option σ :=
  (ReleaseBatch.scannedReplay (batchEffects e call ords ifs) d.routines.length d.banks.length
    (520000-d.bankBytes) (tail.drop 1) s).map Prod.fst

private theorem batch_eq (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (d : Directory) (definition : Bool) (loops : Nat) (h : UInt8) (tail rest : Bytes)
    (b : ReleaseBatch.Batch) (s : σ)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.batch b) rest)) :
    batch e call ords ifs d tail s = ReleaseControl.runAtom e call ords ifs offset s (.batch b) := by
  unfold batch
  have r := ReleaseBatch.native_eq (batchEffects e call ords ifs) d.routines.length
    d.banks.length (520000-d.bankBytes) (tail.drop 1) s
  rw [batch_wire d definition loops h tail rest b got] at r
  rw [r]
  change ((ReleaseBatch.execute (batchEffects e call ords ifs) b s).bind
    (fun result => some (result,rest))).map Prod.fst = _
  cases act : ReleaseBatch.execute (batchEffects e call ords ifs) b s <;>
    simpa [ReleaseControl.runAtom, batchEffects] using act.symm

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

/-- Interpret the non-scanning condition test in enter_branch. -/
private def truthByte : {b : Nat //
    (cFunctionLines! "enter_branch")[14]! =
      "        else if (condition.len != 1 || condition.data[0] != " ++ toString b ++ ")"} :=
  ⟨1, by decide +kernel⟩

private def condition (bytes : Bytes) : Option Bool :=
  if bytes.isEmpty then some false else
    if bytes.length ≠ 1 ∨ bytes[0]!.toNat ≠ truthByte.val then none else some true

private theorem condition_eq (xs : Bytes) :
    condition xs = match xs with | [] => some false | [1] => some true | _ => none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil =>
      by_cases h : x = 1
      · subst x; rfl
      · have ne : x.toNat ≠ 1 := fun e => h (UInt8.toNat_inj.mp e)
        simp [condition, truthByte, h, ne]
    | cons y ys => simp [condition]

/-- The action of the imported execution arm. Atoms receive the machine
after the header debit and dispatch. A batch consumes its original bytes.
A direct call inherits both active caller depths. -/
def execute (e : Effects σ) (call : Invoke σ) (d : Directory) (ords : List Nat)
    (ifs pc : Nat) (header : UInt8) (tail : Bytes) (s : σ) (f : Frame) : Option (Action σ) := do
  let s ← HeaderDispatch.paid e.debit e.dispatch s
  match f with
  | .special (.call id) _ =>
    let depth := ifs + ords.length
    let inherited := HeaderInvoke.plan.depth depth ords.length - HeaderInvoke.plan.loops depth ords.length
    return .atom (← call ords inherited id s)
  | .special (.bank dst kind id age) _ =>
    let (op,dest) := HeaderBank.plan.arguments kind dst
    return .atom (← e.bank ords dest op id age s)
  | .special (.batch _) _ => return .atom (← batch e call ords ifs d tail s)
  | .special (.ordinary h args) _ => return .atom (← e.ordinary ords pc h args s)
  | .ordinary (.op args _) => return .atom (← e.ordinary ords pc header args s)
  | .ordinary (.loop count body _) =>
    let length := HeaderControl.loop.charge count.toNat body.length
    if length = 0 then none else
      return .loop (← e.debit (VM.units length) s)
  | .ordinary (.branch selector _ _ _ _) =>
    let (value,changed) ← e.source ords selector s
    return .branch (← condition value) changed
  | .ordinary .success => none

theorem execute_eq (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Bool)
    (loops : Nat) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes) (s : σ)
    (f : Frame) (decoded : ReleaseControl.frame d definition loops h tail = some f) :
    execute e call d ords ifs pc h tail s f = ReleaseReplay.enter e call ords ifs pc h s f := by
  unfold execute ReleaseReplay.enter
  rw [HeaderDispatch.paid_eq]
  change ((e.debit 1 s).map e.dispatch).bind _ = (e.debit 1 s).bind _
  rw [Option.bind_map]
  congr 1; funext paid
  rw [Function.comp_apply]
  cases f with
  | special atom rest =>
    cases atom with
    | ordinary head args => rfl
    | call id =>
      have args := Prod.mk.inj (HeaderInvoke.arguments_eq (ifs + ords.length) ords.length)
      dsimp only
      rw [args.1,args.2,Nat.add_sub_cancel]
      rfl
    | bank dst kind id age => rfl
    | batch b => dsimp only; rw [batch_eq e call ords ifs d definition loops h tail rest b _ decoded]
  | ordinary f =>
    cases f with
    | success => rfl
    | op args rest => rfl
    | loop count body rest =>
      cases body <;> simp [HeaderControl.charge_eq, guard, VM.units, failure]
    | branch cond width yes no rest =>
      dsimp only
      cases hs : e.source ords cond (e.dispatch paid) with
      | none => rfl
      | some res =>
        obtain ⟨xs,s'⟩ := res
        simp only [bind, hs, Option.bind_some, condition_eq]
        cases xs with
        | nil => rfl
        | cons x xs => cases xs <;> by_cases h : x = 1 <;> simp [h]

/-- Read the actual physical header, then obtain the payload effect and
range decision. A marker is observed by the preceding structural pass
before a body enters execution. -/
def observe (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Bool)
    (loops : Nat) (ords : List Nat) (ifs : Nat) (mem : Bytes) (r : Reader) (s : σ) :
    Option (Frame × Action σ) := do
  let (h,after) ← Reader.byte? mem r
  let f ← ReleaseHeader.operands d definition loops h mem after
  return (f, ← execute e call d ords ifs r.pos h (after.unread mem) s f)

theorem observe_eq (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Bool)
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
