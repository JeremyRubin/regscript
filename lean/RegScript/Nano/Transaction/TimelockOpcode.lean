import RegScript.Nano.Walk.Transaction
import RegScript.Nano.Walk.Equal
import RegScript.CSourceTimelockValue

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe OperandFrame TransactionFields VM

/-- A live operand's short payload agrees bit-for-bit with its
decoded value. Only the actual length prefix is read. -/
theorem byte_value (row : Layout Width m) (f : Frame m) (i : Nat) (live : i<(valueOf row f).length) (fits : i<520) :
    octet f (operandByte row i)=(valueOf row f)[i] := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [octet_at _ _ ⟨k,hk⟩,WalkEqual.row_byte row f i live ⟨k,hk⟩ fits]
  simp only [operandByte,Nat.mod_eq_of_lt fits]

def lockCheck (tx : RegScript.Host.Tx) (idx : UInt32) (mode : CTimelock.Mode) (xs : Bytes) : Option Unit := do
  let inp ← tx.inputs[idx.toNat]?
  let amount ← PolicyNumber.timelockAmount xs
  guard (CTimelock.allowed mode.op tx.version tx.lockTime inp.sequence amount.toUInt64)

theorem check_payload (tx : RegScript.Host.Tx) (idx : UInt32) (raw : Layout (total (shape tx)*8) m) (row : Layout Width m)
    (f : Frame m) (inputs : raw.get f=encode tx idx) (mode : CTimelock.Mode) :
    eval (.word (rowSize row.pin) 5 (fun n => TimelockCompare.check (shape tx) raw (operandByte row) n mode)) f=
      (lockCheck tx idx mode (valueOf row f)).map (fun _ => f) := by
  let xs := valueOf row f
  have size := value_length row f
  change (if number f (rowSize row.pin)≤5 then eval (TimelockCompare.check _ raw (operandByte row) (number f (rowSize row.pin)) mode) f else none)=_
  rw [size]
  by_cases fits : xs.length≤5
  · rw [if_pos fits,TimelockCompare.check_eq tx idx raw f inputs _ xs fits (fun i live => byte_value row f i live (by omega))]
    unfold lockCheck
    cases tx.inputs[idx.toNat]? with
    | none => rfl
    | some inp =>
      cases PolicyNumber.timelockAmount xs with
      | none => rfl
      | some x =>
        simp only [bind,Option.bind_some]
        cases CTimelock.allowed mode.op tx.version tx.lockTime inp.sequence x.toUInt64 <;> rfl
  · rw [if_neg fits]
    have reject : PolicyNumber.timelockAmount xs=none := by
      simp [PolicyNumber.timelockAmount,fits,guard,failure]
    change none=(lockCheck tx idx mode xs).map _
    simp only [lockCheck,reject,bind,Option.bind_none]
    cases tx.inputs[idx.toNat]? <;> rfl

theorem lock_source (tx : RegScript.Host.Tx) (idx : UInt32) (inp : RegScript.Host.Input) (selected : tx.inputs[idx.toNat]?=some inp)
    (ctx : Context) (version : (ctx.version%(2^32)).toNat=tx.version.toNat) (time : ctx.lockTime=tx.lockTime)
    (seq_ : ctx.sequence=inp.sequence) (mode : CTimelock.Mode) (xs : Bytes) :
    lockCheck tx idx mode xs=CSource.PolicyExec.Timelock.evaluate mode ctx xs := by
  rw [CSource.PolicyExec.Timelock.evaluate_eq]
  simp only [lockCheck,selected,bind,Option.bind_some]
  cases parsed : PolicyNumber.timelockAmount xs with
  | none => simp [VM.timelock,parsed]
  | some v =>
    have wide : v.toUInt64.toNat=v := by
      have number := CTimelock.amount_eq xs
      cases flag : CTimelock.amountBits xs with
      | none => simp [flag,parsed] at number
      | some amount => simp [flag,parsed] at number;rw [number];simp
    have raw := CTimelock.criteria mode ctx tx.version v.toUInt64 version xs (parsed.trans (congrArg some wide.symm))
    rw [raw,time,seq_];rfl

private theorem byteJump (pins : BytePins m) (k : Nat → Plan m) (f : Frame m) :
    eval (.word pins 255 k) f=eval (k (octet f pins).toNat) f := by
  have bound : (octet f pins).toNat<256 := (octet f pins).toNat_lt
  change (if (octet f pins).toNat≤255 then _ else none)=_
  rw [if_pos (by omega)];rfl

theorem lock_gate {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs) (w : Layout width m)
    (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m)
    (short : 8≤bs)
    (fallback : UInt8 → Nat → Nat → Plan m) (h : UInt8) (pc : Nat) (f : Frame m)
    (mode : CTimelock.Mode) (tag : UInt8) (family : h.toNat/16=11)
    (cmd : octet (p.source.get f) (p.code (pc+1))=mode.op) (operand : octet (p.source.get f) (p.code (pc+2))=tag) :
    eval (plan p w raw leaf annex short fallback h pc 3) f=
      eval (WalkValue.source p.store (valueRow w) short p.fee tag.toNat (.word (rowSize (valueRow w).pin) 5
        (fun len => TimelockCompare.check s raw (operandByte (valueRow w)) len mode))) f := by
  rw [plan,if_neg (by omega),if_pos family,byteJump]
  have tag1 : octet f (code p (pc+1))=mode.op := cmd
  rw [tag1]
  have same (m : CTimelock.Mode) : eval (locks p s raw w short m pc 3) f =
      eval (WalkValue.source p.store (valueRow w) short p.fee tag.toNat (.word (rowSize (valueRow w).pin) 5
        (fun len => TimelockCompare.check s raw (operandByte (valueRow w)) len m))) f := by
    rw [locks,if_neg (by decide),byteJump]
    change eval (WalkValue.source _ _ _ _ (octet (p.source.get f) (p.code (pc+2))).toNat _) f=_
    rw [operand]
  cases mode <;> apply same

/-- The imported policy switch consumes its two operand bytes before
performing the metered selector read and evaluating the lock. -/
theorem source_lock (host : ReleaseMachine.Host) (ords : List Nat) (pc dst : Nat) (st : ReleaseMachine.State)
    (mode : CTimelock.Mode) (sel : UInt8) (rest : Bytes) (code : st.code=mode.op::sel::rest) :
    ReleaseMachine.sourcePolicy host ords pc dst st =
      (ReleaseMachine.source ords.head? sel {st with code:=rest}).bind (fun v =>
        (CSource.PolicyExec.Timelock.evaluate mode host.context v.1).map (fun _ => ((),v.2))) := by
  rw [ReleaseMachine.sourcePolicy_eq]
  simp only [ReleaseMachine.policy,ReleaseMachine.codeByte,code,bind,StateT.bind,pure,Option.bind_some]
  have arm : CSource.ReleaseRoute.wireArm mode.op = .timelock := by cases mode <;> rfl
  have other : ReleaseSliceFields.policyForm mode.op = none := by cases mode <;> rfl
  have plain : ReleaseProduct.handles mode.op = false := by cases mode <;> rfl
  simp only [arm,other,plain,Bool.false_eq_true,if_false]
  have input_ : ReleaseMachine.input false ords {st with code:=sel::rest} =
      ReleaseMachine.source ords.head? sel {st with code:=rest} := rfl
  have stage (v : Bytes × ReleaseMachine.State) : (do
      let kind ← liftM (some mode)
      liftM (VM.timelock host.context kind.op v.1) : ReleaseMachine.Op Unit) v.2 =
      (CSource.PolicyExec.Timelock.evaluate mode host.context v.1).map (fun _ => ((),v.2)) := by
    rw [CSource.PolicyExec.Timelock.evaluate_eq]
    have liftEq (u : Option Unit) : (liftM u : ReleaseMachine.Op Unit) v.2=u.map (fun _ => ((),v.2)) := by
      cases u with
      | none => rfl
      | some a => cases a;rfl
    exact liftEq _
  cases mode <;> simp only [ReleaseMachine.runArm,bind,StateT.bind,input_] <;>
    apply congrArg _ <;> funext v <;> apply stage

end RegScript.NanoBase.WalkTransaction
